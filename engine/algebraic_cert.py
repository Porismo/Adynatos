"""Certified Farkas / Chvatal-Gomory ILP, Buchberger Nullstellensatz, and exact LDL^T SOS engine.

Orchestrates `ilp_cert`, `nullstellensatz`, and `sos_cert`, parses `Probe.lean` records,
and emits kernel-checked Lean proofs using `lean/AlgebraicCert.lean` (re-exporting all
sub-engine entrypoints for backward compatibility).
"""
from itertools import product
from math import gcd

import ilp_cert
from ilp_cert import (
    MAX_BB_DEPTH, MAX_BB_NODES, MAX_CG_ROUNDS, MAX_SIMPLEX_ITERS,
    _extract_cg_cuts, _extract_direct_gcd_cuts, _finalize_ilp, _lcm_denoms,
    _pivot, _prune_ilp_tree, _remap_ilp_tree, _solve_lp_phase1, prove_ilp,
)
import nullstellensatz
from nullstellensatz import (
    MAX_GB_BASIS, MAX_GB_DEG, MAX_GB_SPOLYS, prove_nullstellensatz,
)
import poly
import sos_cert
from sos_cert import (
    MAX_SOS_VARS, _extract_quadratic_linear_part, _sos_from_gram,
    ldlt_decompose, prove_sos, sos_bounds, sos_decompose_poly,
)


def parse_record(record):
    """Extract sparse `(vars_list, eqs, ineqs)` from a `Probe.lean` record.

    Each inequality `{poly, strict}` becomes `p >= 0` (subtracting 1 when `strict=True`).
    """
    eqs = []
    for t in record.get('polynomials', ()):
        try:
            eqs.append(poly.from_tree(t))
        except ValueError:
            continue
    ineqs = []
    for item in record.get('inequalities', ()):
        try:
            p = poly.from_tree(item['poly'])
        except ValueError:
            continue
        if item.get('strict'):
            p = poly.sub(p, poly.const(1))
        ineqs.append(p)
    all_vars = sorted({v for p in eqs + ineqs for v in poly.variables(p)})
    return all_vars, eqs, ineqs


def _discover_block(vars_list, eqs, ineqs):
    """Run ILP, SOS, and Nullstellensatz on one connected component `(vars_list, eqs, ineqs)`."""
    if not eqs and not ineqs:
        return None
    # P3 Cheap-before-expensive witness screen: if a small integer tuple satisfies
    # every equation and inequality, no pure (eqs, ineqs) refutation exists!
    if poly.has_small_witness(vars_list, eqs, ineqs):
        return None
    # Single linear equation with small content (<= 16) and no inequalities is handled
    # natively by `Adynatos.Residues.reject`.
    skip_ilp = False
    if not ineqs and len(eqs) == 1 and poly.is_linear(eqs[0]):
        coeffs, _ = poly.linear_parts(eqs[0])
        if coeffs and gcd(*coeffs.values()) <= 16:
            skip_ilp = True
    plan = None if skip_ilp else prove_ilp(vars_list, eqs, ineqs)
    if plan is None:
        plan = prove_sos(vars_list, eqs, ineqs)
    if plan is None:
        plan = prove_nullstellensatz(eqs)
        if plan is not None and plan['kind'] == 'nullstellensatz_mod' and not ineqs and plan['mod'] <= 16:
            if len(eqs) == 1:
                plan = None
            elif len(eqs) == 2:
                mod = plan['mod']
                for comb in (poly.sub(eqs[0], eqs[1]), poly.add(eqs[0], eqs[1])):
                    red = {m: c % mod for m, c in comb.items() if c % mod != 0}
                    vs = poly.variables(red)
                    if len(vs) <= 3 and mod ** len(vs) <= 256:
                        if not any(poly.eval_mod(red, dict(zip(vs, tup)), mod) == 0
                                   for tup in product(range(mod), repeat=len(vs))):
                            plan = None
                            break
    return plan


def discover(record):
    """Try Farkas/CG/B&B ILP, SOS/Positivstellensatz, and Buchberger Nullstellensatz on a record.

    Law 3: decomposes decoupled `(eqs, ineqs)` via Tarjan connected components (smallest first)
    so independent blocks never inflate LP/SOS/Gröbner dimension or defeat small-witness screens.
    """
    vars_list, eqs, ineqs = parse_record(record)
    if not eqs and not ineqs:
        return None
    comps = poly.connected_components(vars_list, eqs, ineqs)
    if len(comps) > 1:
        for cvars, ceq_idx, cineq_idx, _, _ in comps:
            ceqs = [eqs[i] for i in ceq_idx]
            cineqs = [ineqs[j] for j in cineq_idx]
            plan = _discover_block(cvars, ceqs, cineqs)
            if plan is not None:
                return dict(
                    method='algebraic_cert',
                    poly=None,
                    variables=[f'x{i}' for i in range(len(cvars))],
                    args=cvars,
                    plan=dict(plan, vars_list=cvars, eqs=ceqs, ineqs=cineqs),
                )
        return None
    plan = _discover_block(vars_list, eqs, ineqs)
    if plan is None:
        return None
    return dict(
        method='algebraic_cert',
        poly=None,
        variables=[f'x{i}' for i in range(len(vars_list))],
        args=vars_list,
        plan=dict(plan, vars_list=vars_list, eqs=eqs, ineqs=ineqs),
    )


def _var_names(vars_list):
    return {v: f'x{i}' for i, v in enumerate(vars_list)}


def _emit_sq_sum(squares, names):
    if not squares:
        return '(0 : ℤ)'
    parts = [f'({w} : ℤ) * ({poly.to_lean(L, names)}) ^ 2' for w, L in squares]
    return ' + '.join(parts)


def _emit_ilp_tree(tree, eq_names, ineq_names, var_names, pad='  '):
    """Emit Lean tactic lines closing `False` from `eq_names` (`= 0`) and `ineq_names` (`0 ≤ ...`)."""
    kind = tree['kind']
    if kind == 'const_eq':
        en = eq_names[tree['eq_pos']]
        return [f'{pad}exact Adynatos.AlgebraicCert.nullstellensatz_unsat (by norm_num : ({tree["c"]} : ℤ) ≠ 0) {en}']
    if kind == 'farkas':
        em = tree['eq_mults']
        im = tree['ineq_mults']
        nc = tree['neg_const']
        pos_terms = [f'({u} : ℤ) * ({ineq_names[j][1]})' for j, u in enumerate(im) if u > 0]
        S_expr = ' + '.join(pos_terms) if pos_terms else '(0 : ℤ)'
        # Prove `0 ≤ S_expr` from `ineq_names[j][0] : 0 ≤ expr`.
        if not pos_terms:
            hS_proof = 'by norm_num'
        else:
            hS_proof = 'by linarith only [' + ', '.join(ineq_names[j][0] for j, u in enumerate(im) if u > 0) + ']'
        # Prove `S_expr = -nc` using `linear_combination` over `eq_names`.
        lc_terms = [f'({-l}) * {eq_names[i]}' for i, l in enumerate(em) if l != 0]
        heq_proof = 'by linear_combination ' + ' + '.join(lc_terms) if lc_terms else 'by ring'
        return [
            f'{pad}have hS : (0 : ℤ) ≤ {S_expr} := {hS_proof}',
            f'{pad}have heq : {S_expr} = -({nc} : ℤ) := {heq_proof}',
            f'{pad}exact Adynatos.AlgebraicCert.nonneg_unsat hS (by norm_num) heq',
        ]
    if kind == 'cg':
        lines = []
        cur_ineqs = list(ineq_names)
        for idx, cut in enumerate(tree['cuts']):
            cname = f'hcg_{len(cur_ineqs)}_{idx}'
            em = cut['eq_mults']
            im = cut['ineq_mults']
            m_div = cut['m']
            L_str = poly.to_lean(cut['L'], var_names)
            c0 = cut['c']
            cut_str = poly.to_lean(cut['cut'], var_names)
            pos_hyps = [cur_ineqs[j][0] for j, u in enumerate(im) if u > 0]
            pos_terms = [f'({u} : ℤ) * ({cur_ineqs[j][1]})' for j, u in enumerate(im) if u > 0]
            S_expr = ' + '.join(pos_terms) if pos_terms else '(0 : ℤ)'
            lc_terms = [f'({-l}) * {eq_names[i]}' for i, l in enumerate(em) if l != 0]
            comb_rhs = f'({m_div} : ℤ) * ({L_str}) + ({c0} : ℤ)'
            hnonneg = 'by norm_num' if not pos_hyps else f'by linarith only [{", ".join(pos_hyps)}]'
            heq_comb = ('by linear_combination ' + ' + '.join(lc_terms)) if lc_terms else 'by ring'
            q_cut = c0 // m_div
            lines += [
                f'{pad}have {cname} : (0 : ℤ) ≤ {cut_str} := by',
                f'{pad}  have h0 : (0 : ℤ) ≤ {S_expr} := {hnonneg}',
                f'{pad}  have h1 : {S_expr} = {comb_rhs} := {heq_comb}',
                f'{pad}  have h2 := Adynatos.AlgebraicCert.cg_nonneg_q (m := ({m_div} : ℤ)) (L := {L_str}) (c := ({c0} : ℤ)) (q := ({q_cut} : ℤ)) (by norm_num) (by norm_num) (by linarith only [h0, h1])',
                f'{pad}  linarith only [h2]',
            ]
            cur_ineqs.append((cname, cut_str))
        lines += _emit_ilp_tree(tree['child'], eq_names, cur_ineqs, var_names, pad)
        return lines
    if kind == 'branch':
        vn = var_names[tree['var']]
        k = tree['k']
        depth_tag = len(ineq_names)
        hl = f'hbl_{depth_tag}'
        hr = f'hbr_{depth_tag}'
        l_expr = f'({k} : ℤ) - {vn}'
        r_expr = f'{vn} - ({k + 1} : ℤ)'
        lines = [f'{pad}rcases Adynatos.AlgebraicCert.split_le_ge {vn} ({k} : ℤ) with {hl} | {hr}']
        lines.append(f'{pad}·')
        lines += _emit_ilp_tree(tree['left'], eq_names, ineq_names + [(hl, l_expr)], var_names, pad + '  ')
        lines.append(f'{pad}·')
        lines += _emit_ilp_tree(tree['right'], eq_names, ineq_names + [(hr, r_expr)], var_names, pad + '  ')
        return lines
    raise ValueError(f'unknown ilp tree node {kind!r}')


def emit(_poly, variables, plan):
    """Emit `(prop_str, proof_str)` for any `algebraic_cert` plan."""
    vars_list = plan['vars_list']
    eqs = plan['eqs']
    ineqs = plan['ineqs']
    names = _var_names(vars_list)
    vdecl = ' '.join(names[v] for v in vars_list)

    # Determine which equations and inequalities are actually referenced so the emitted theorem
    # takes ONLY the hypotheses it uses (keeping `Steps.lean` minimal and easy for `grind`!).
    kind = plan['kind']
    used_eqs = []
    used_ineqs = []
    if kind == 'ilp':
        used_eqs = list(plan['eq_indices'])
        used_ineqs = list(plan['ineq_indices'])
    elif kind == 'sos_direct':
        if plan['source_kind'] == 'eq':
            used_eqs = [plan['source_idx']]
        else:
            used_ineqs = [plan['source_idx']]
    elif kind == 'sos_ilp':
        eq_set = set(plan['ilp']['eq_indices'])
        ineq_set = {idx for idx in plan['ilp']['ineq_indices'] if idx < plan['base_ineq_count']}
        for d in plan['derived']:
            if d['source_kind'] == 'eq':
                eq_set.add(d['source_idx'])
            else:
                ineq_set.add(d['source_idx'])
        used_eqs = sorted(eq_set)
        used_ineqs = sorted(ineq_set)
    elif kind in ('nullstellensatz', 'nullstellensatz_mod'):
        used_eqs = [i for i, q in zip(plan['eq_indices'], plan['cofactors']) if q]
        if not used_eqs:
            used_eqs = list(plan['eq_indices'])

    eq_map = {orig: k for k, orig in enumerate(used_eqs)}
    ineq_map = {orig: k for k, orig in enumerate(used_ineqs)}

    hyps = []
    intro_names = []
    for k, orig in enumerate(used_eqs):
        hyps.append(f'({poly.to_lean(eqs[orig], names)} = 0)')
        intro_names.append(f'heq{k}')
    for k, orig in enumerate(used_ineqs):
        hyps.append(f'((0 : ℤ) ≤ {poly.to_lean(ineqs[orig], names)})')
        intro_names.append(f'hin{k}')

    prefix = f'∀ {vdecl} : ℤ, ' if vdecl else ''
    prop = prefix + ''.join(f'{h} → ' for h in hyps) + 'False'
    intro_line = f'intro {" ".join([names[v] for v in vars_list] + intro_names)}'
    lines = [intro_line]

    if kind == 'ilp':
        eq_hnames = [f'heq{eq_map[orig]}' for orig in plan['eq_indices']]
        ineq_hnames = [(f'hin{ineq_map[orig]}', poly.to_lean(ineqs[orig], names))
                       for orig in plan['ineq_indices']]
        lines += _emit_ilp_tree(plan['tree'], eq_hnames, ineq_hnames, names, pad='')
    elif kind == 'sos_direct':
        S_expr = _emit_sq_sum(plan['squares'], names)
        c = plan['const']
        den = plan['denom']
        sgn = plan['sign']
        if plan['source_kind'] == 'eq':
            hn = f'heq{eq_map[plan["source_idx"]]}'
            lines += [
                f'have hS : (0 : ℤ) ≤ {S_expr} := by positivity',
                f'have heq : {S_expr} = -({c} : ℤ) := by linear_combination ({den * sgn} : ℤ) * {hn}',
                'exact Adynatos.AlgebraicCert.nonneg_unsat hS (by norm_num) heq',
            ]
        else:
            hn = f'hin{ineq_map[plan["source_idx"]]}'
            g_str = poly.to_lean(ineqs[plan['source_idx']], names)
            lines += [
                f'have hS : (0 : ℤ) ≤ ({den} : ℤ) * ({g_str}) + ({S_expr}) := by',
                f'  have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                f'  linarith only [{hn}, hsq]',
                f'have heq : ({den} : ℤ) * ({g_str}) + ({S_expr}) = -({c} : ℤ) := by ring',
                'exact Adynatos.AlgebraicCert.nonneg_unsat hS (by norm_num) heq',
            ]
    elif kind == 'sos_ilp':
        # Derive each quadratic-SOS linear inequality first, then replay the ILP tree.
        derived_names = []
        for idx_d, d in enumerate(plan['derived']):
            dname = f'hsos_{idx_d}'
            S_expr = _emit_sq_sum(d['squares'], names)
            ineq_str = poly.to_lean(d['ineq'], names)
            den = d['denom']
            sgn = d['sign']
            if d['source_kind'] == 'eq':
                hn = f'heq{eq_map[d["source_idx"]]}'
                lines += [
                    f'have {dname} : (0 : ℤ) ≤ {ineq_str} := by',
                    f'  have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'  have hid : {ineq_str} = {S_expr} := by linear_combination ({-den * sgn} : ℤ) * {hn}',
                    '  linarith only [hsq, hid]',
                ]
            else:
                hn = f'hin{ineq_map[d["source_idx"]]}'
                g_str = poly.to_lean(ineqs[d['source_idx']], names)
                lines += [
                    f'have {dname} : (0 : ℤ) ≤ {ineq_str} := by',
                    f'  have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'  have hid : {ineq_str} = ({den} : ℤ) * ({g_str}) + ({S_expr}) := by ring',
                    f'  linarith only [{hn}, hsq, hid]',
                ]
            derived_names.append((dname, ineq_str))
        ilp = plan['ilp']
        eq_hnames = [f'heq{eq_map[orig]}' for orig in ilp['eq_indices']]
        ineq_hnames = []
        for orig in ilp['ineq_indices']:
            if orig < plan['base_ineq_count']:
                ineq_hnames.append((f'hin{ineq_map[orig]}', poly.to_lean(ineqs[orig], names)))
            else:
                ineq_hnames.append(derived_names[orig - plan['base_ineq_count']])
        lines += _emit_ilp_tree(ilp['tree'], eq_hnames, ineq_hnames, names, pad='')
    elif kind == 'nullstellensatz':
        terms = []
        for orig, q in zip(plan['eq_indices'], plan['cofactors']):
            if q:
                terms.append(f'({poly.to_lean(q, names)}) * heq{eq_map[orig]}')
        lc = ' + '.join(terms) if terms else '0'
        lines += [
            f'have h0 : ({plan["const"]} : ℤ) = 0 := by linear_combination {lc}',
            f'exact Adynatos.AlgebraicCert.nullstellensatz_unsat (by norm_num : ({plan["const"]} : ℤ) ≠ 0) h0',
        ]
    elif kind == 'nullstellensatz_mod':
        terms = []
        for orig, q in zip(plan['eq_indices'], plan['cofactors']):
            if q:
                terms.append(f'({poly.to_lean(q, names)}) * heq{eq_map[orig]}')
        lc = ' + '.join(terms) if terms else '0'
        R_str = poly.to_lean(plan['R'], names)
        lines += [
            f'have h0 : ({plan["mod"]} : ℤ) * ({R_str}) + ({plan["rem"]} : ℤ) = 0 := by linear_combination {lc}',
            'omega',
        ]
    return prop, '\n'.join(lines)
