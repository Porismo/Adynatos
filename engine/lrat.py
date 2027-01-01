"""Kernel-checked SAT/LRAT refutation engine and finite-domain/CSP/bounded-int encoders.

Builds on `sat_cdcl` (CDCL + 1-UIP + LRAT verification/pruning) to provide:
  - Encoders for raw CNF, graph k-coloring, pigeonhole PHP(n, m), and bounded integer
    polynomial/inequality/disjunction systems (with unary-first Wos-Overbeek subsumption,
    UNSAT-core clause/atom compaction, and Boyer-Moore zero-`simp_all` Lean emission).
  - `discover(record)` + `emit(...)` for `theorems.py`, plus standalone CLI
    `engine/lrat.py --cases FILE --out DIR` verified by Lean + Nanoda.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import re
import shutil
import tempfile

import algebraic_cert
import poly
import sat_cdcl
from sat_cdcl import (
    MAX_CDCL_CONFLICTS, _extract_rup_hints, _scan_clause, _try_cadical_lrat,
    _verify_rup_step, extract_unsat_core, prune_lrat_steps, solve_cnf_lrat, verify_lrat,
)

MAX_DOMAIN_SIZE = 24
MAX_TUPLE_PRODUCT = 2048
MAX_TOTAL_CLAUSES = 2500


def encode_graph_coloring(num_vertices, edges, k):
    """Encode proper k-coloring of graph (0..num_vertices-1, edges) as CNF."""
    def vid(u, c):
        return u * k + c + 1
    clauses = []
    for u in range(num_vertices):
        clauses.append([vid(u, c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-vid(u, c1), -vid(u, c2)])
    for u, v in edges:
        if u == v:
            clauses.append([])
            continue
        for c in range(k):
            clauses.append([-vid(u, c), -vid(v, c)])
    return num_vertices * k, clauses


def encode_pigeonhole(pigeons, holes):
    """Encode PHP(pigeons, holes) as CNF."""
    def vid(p, h):
        return p * holes + h + 1
    clauses = []
    for p in range(pigeons):
        clauses.append([vid(p, h) for h in range(holes)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-vid(p1, h), -vid(p2, h)])
    return pigeons * holes, clauses


# ---------------------------------------------------------------------------
# Bounded Integer Polynomial / Inequality / Disjunction -> LRAT Theorem Prover
# ---------------------------------------------------------------------------

def _extract_domains(vars_list, eqs, ineqs, disjs):
    """Infer finite integer domains `{v: dict(vals=[...], source=...)}` from:
       1. explicit `disjunctions` (`x = c1 ∨ x = c2 ∨ ...`),
       2. explicit linear box inequalities `lo <= x` and `x <= hi`,
       3. exact SOS bounding boxes from `algebraic_cert.sos_bounds`.
    """
    domains = {}
    for idx, item in enumerate(disjs):
        v = item['var']
        vals = sorted(set(item['values']))
        if 1 <= len(vals) <= MAX_DOMAIN_SIZE:
            domains[v] = dict(vals=vals, kind='disj', disj_idx=idx)

    lows = {}
    highs = {}
    for j, g in enumerate(ineqs):
        if not poly.is_linear(g):
            continue
        coeffs, c0 = poly.linear_parts(g)
        if len(coeffs) != 1:
            continue
        v, a = next(iter(coeffs.items()))
        if a > 0:
            lo = (-c0 + a - 1) // a
            if v not in lows or lo > lows[v][0]:
                lows[v] = (lo, j)
        elif a < 0:
            hi = c0 // (-a)
            if v not in highs or hi < highs[v][0]:
                highs[v] = (hi, j)
    for v in vars_list:
        if v in lows and v in highs:
            lo, lo_idx = lows[v]
            hi, hi_idx = highs[v]
            if lo <= hi and (hi - lo + 1) <= MAX_DOMAIN_SIZE:
                vals = list(range(lo, hi + 1))
                if v not in domains or len(vals) < len(domains[v]['vals']):
                    domains[v] = dict(vals=vals, kind='box', lo=lo, hi=hi,
                                      lo_idx=lo_idx, hi_idx=hi_idx)

    missing = [v for v in vars_list if v not in domains]
    if missing:
        sb = algebraic_cert.sos_bounds(eqs, ineqs)
        for v in missing:
            info = sb.get(v)
            if info is not None and (2 * info['bound'] + 1) <= MAX_DOMAIN_SIZE:
                B = info['bound']
                domains[v] = dict(vals=list(range(-B, B + 1)), kind='sos_box',
                                  lo=-B, hi=B, sos=info)

    return domains


def _parse_full_record(record):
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
    diseqs = []
    for item in record.get('disequalities', ()):
        try:
            diseqs.append(poly.from_tree(item['poly']))
        except ValueError:
            continue
    disjs = list(record.get('disjunctions', ()))
    all_vars = sorted({
        *(v for p in eqs + ineqs + diseqs for v in poly.variables(p)),
        *(d['var'] for d in disjs),
    })
    return all_vars, eqs, ineqs, diseqs, disjs


def _compact_atoms(clauses, steps, atom_id):
    """Renumber SAT variable IDs occurring in `clauses` contiguously to `1..K`."""
    used_atoms = sorted({abs(l) for c in clauses for l in c})
    remap = {old: new for new, old in enumerate(used_atoms, start=1)}
    def _map_cl(cl):
        return [remap[l] if l > 0 else -remap[-l] for l in cl]
    new_clauses = [_map_cl(c) for c in clauses]
    new_steps = []
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            new_steps.append(('add', cid, _map_cl(cl), hints))
        else:
            new_steps.append(st)
    new_atom_id = {k: remap[v] for k, v in atom_id.items() if v in remap}
    return new_clauses, new_steps, new_atom_id, len(used_atoms)


def discover_bounded(vars_list, eqs, ineqs, diseqs=(), disjs=()):
    """Encode a finite-domain integer constraint system into CNF and prove UNSAT via LRAT.

    Law 3: decomposes decoupled systems via Tarjan connected components so a bounded
    impossible component still closes even if another component is unbounded.
    Applies unary-first Wos-Overbeek subsumption before solving, and backward UNSAT-core
    clause + atom compaction after solving so the Lean proof only certifies core clauses.
    """
    if not vars_list:
        return None
    comps = poly.connected_components(vars_list, eqs, ineqs, diseqs, disjs)
    if len(comps) > 1:
        for cvars, ceq_i, cin_i, cdis_i, cdj_i in comps:
            res = discover_bounded(
                cvars,
                [eqs[i] for i in ceq_i],
                [ineqs[i] for i in cin_i],
                [diseqs[i] for i in cdis_i],
                [disjs[i] for i in cdj_i],
            )
            if res is not None:
                return res
        return None
    domains = _extract_domains(vars_list, eqs, ineqs, disjs)
    if not all(v in domains for v in vars_list):
        return None

    atom_id = {}
    nxt = 1
    for v in vars_list:
        for a in domains[v]['vals']:
            atom_id[(v, a)] = nxt
            nxt += 1
    num_vars = nxt - 1

    clauses = []
    clause_just = []

    # 1. Domain clauses: at-least-one and pairwise at-most-one.
    for v in vars_list:
        vals = domains[v]['vals']
        clauses.append([atom_id[(v, a)] for a in vals])
        clause_just.append(('domain', v))
        for i in range(len(vals)):
            for j in range(i + 1, len(vals)):
                clauses.append([-atom_id[(v, vals[i])], -atom_id[(v, vals[j])]])
                clause_just.append(('amo', v, vals[i], vals[j]))

    # 2. Constraint clauses sorted by arity (unary first) with unary subsumption!
    constraints = []
    for i, e in enumerate(eqs):
        constraints.append(('eq', i, e, lambda val: val == 0))
    for j, g in enumerate(ineqs):
        constraints.append(('ineq', j, g, lambda val: val >= 0))
    for k, d in enumerate(diseqs):
        constraints.append(('diseq', k, d, lambda val: val != 0))
    constraints.sort(key=lambda item: len([v for v in poly.variables(item[2]) if v in domains]))

    forbidden_unary = set()
    budget_hit = False
    for kind, idx, p, pred in constraints:
        if budget_hit:
            break
        vs = [v for v in poly.variables(p) if v in domains]
        prod_sz = 1
        too_big = False
        for v in vs:
            prod_sz *= len(domains[v]['vals'])
            if prod_sz > MAX_TUPLE_PRODUCT:
                too_big = True
                break
        if too_big:
            continue
        for tup in product(*(domains[v]['vals'] for v in vs)):
            if len(vs) > 1 and any((v, a) in forbidden_unary for v, a in zip(vs, tup)):
                continue
            env = dict(zip(vs, tup))
            if not pred(poly.eval_at(p, env)):
                cl = [-atom_id[(v, a)] for v, a in zip(vs, tup)]
                clauses.append(cl)
                clause_just.append((kind, idx, list(zip(vs, tup))))
                if len(vs) == 1:
                    forbidden_unary.add((vs[0], tup[0]))
                if len(clauses) >= MAX_TOTAL_CLAUSES:
                    budget_hit = True
                    break

    status, payload = solve_cnf_lrat(num_vars, clauses)
    if status != 'UNSAT':
        return None

    # 3. Backward UNSAT-core clause pruning + SAT atom compaction!
    core_idx, core_clauses, core_steps = extract_unsat_core(clauses, payload)
    core_just = [clause_just[i] for i in core_idx]
    comp_clauses, comp_steps, comp_atom_id, comp_num_vars = _compact_atoms(
        core_clauses, core_steps, atom_id
    )
    if verify_lrat(comp_clauses, comp_steps):
        clauses, steps, atom_id, num_vars = comp_clauses, comp_steps, comp_atom_id, comp_num_vars
        clause_just = core_just
    else:
        clauses, steps = core_clauses, core_steps
        clause_just = core_just

    # Restrict `vars_list` to variables actually referenced by core clauses (preserving order).
    live_vars = sorted({v for v, _ in atom_id} | {
        j[1] for j in clause_just if j[0] in ('domain', 'amo')
    } | {
        v for j in clause_just if j[0] in ('eq', 'ineq', 'diseq') for v, _ in j[2]
    })
    if not live_vars:
        live_vars = list(vars_list)

    return dict(
        kind='lrat_bounded',
        vars_list=live_vars,
        eqs=eqs,
        ineqs=ineqs,
        diseqs=diseqs,
        disjs=disjs,
        domains=domains,
        num_vars=num_vars,
        atom_id=atom_id,
        clauses=clauses,
        clause_just=clause_just,
        steps=steps,
    )


def discover(record):
    """`theorems.py` registry entrypoint for bounded integer / finite-domain LRAT refutations."""
    vars_list, eqs, ineqs, diseqs, disjs = _parse_full_record(record)
    plan = discover_bounded(vars_list, eqs, ineqs, diseqs, disjs)
    if plan is None:
        return None
    return dict(
        method='lrat',
        poly=None,
        variables=[f'x{i}' for i in range(len(plan['vars_list']))],
        args=plan['vars_list'],
        plan=plan,
    )


def format_lrat_formula(clauses):
    return '[' + ', '.join('[' + ', '.join(str(l) for l in c) + ']' for c in clauses) + ']'


def format_lrat_steps(steps):
    parts = []
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            cl_s = '[' + ', '.join(str(l) for l in cl) + ']'
            h_s = '[' + ', '.join(str(h) for h in hints) + ']'
            parts.append(f'.add {cid} {cl_s} {h_s}')
        else:
            ids_s = '[' + ', '.join(str(i) for i in st[1]) + ']'
            parts.append(f'.del {ids_s}')
    return '[' + ', '.join(parts) + ']'


def _emit_neg_tuple(pairs, atom_id, names, discharge_expr):
    """Build linear-size Boyer-Moore proof term for a negative-literal forbidden tuple clause."""
    n = len(pairs)
    if n == 1:
        (v, a) = pairs[0]
        return f'Adynatos.Lrat.evalClause_neg_1 (by decide) rfl (by rintro rfl; {discharge_expr})'
    if n == 2:
        return f'Adynatos.Lrat.evalClause_neg_2 (by decide) (by decide) rfl rfl (by rintro rfl rfl; {discharge_expr})'
    if n == 3:
        return f'Adynatos.Lrat.evalClause_neg_3 (by decide) (by decide) (by decide) rfl rfl rfl (by rintro rfl rfl rfl; {discharge_expr})'
    # General arity n >= 4: chain `evalClause_neg_cons` linearly (zero exponential `by_cases`).
    inner = f'(by {discharge_expr})'
    for idx in range(n - 1, -1, -1):
        h = f'hp_{idx}'
        if idx == n - 1:
            inner = f'Adynatos.Lrat.evalClause_neg_1 (by decide) rfl (fun {h} => by subst {h}; {discharge_expr})'
        else:
            inner = f'Adynatos.Lrat.evalClause_neg_cons (by decide) rfl (fun {h} => by subst {h}; exact {inner})'
    return inner


def emit(_poly, variables, plan):
    """Emit a Lean proof verified by `Adynatos.Lrat.lrat_unsat` + `decide +kernel`.

    Uses Boyer-Moore clause-satisfaction lemmas (`evalClause_pos_eq`, `evalClause_amo`,
    `evalClause_neg_1/2/3/cons`) — zero `simp_all`, zero `by_cases`.
    """
    vars_list = plan['vars_list']
    eqs = plan['eqs']
    ineqs = plan['ineqs']
    diseqs = plan['diseqs']
    disjs = plan['disjs']
    domains = plan['domains']
    clauses = plan['clauses']
    clause_just = plan['clause_just']
    steps = plan['steps']
    atom_id = plan['atom_id']

    # Collect ONLY hypotheses actually referenced by core clauses!
    used_eqs = set()
    used_ineqs = set()
    used_diseqs = set()
    used_disjs = set()
    used_dom_vars = set()
    for j in clause_just:
        kind = j[0]
        if kind == 'domain':
            v = j[1]
            used_dom_vars.add(v)
            dom = domains[v]
            if dom['kind'] == 'disj':
                used_disjs.add(dom['disj_idx'])
            elif dom['kind'] == 'box':
                used_ineqs.add(dom['lo_idx'])
                used_ineqs.add(dom['hi_idx'])
            elif dom['kind'] == 'sos_box':
                sb = dom['sos']
                if sb['source_kind'] == 'eq':
                    used_eqs.add(sb['source_idx'])
                else:
                    used_ineqs.add(sb['source_idx'])
        elif kind == 'eq':
            used_eqs.add(j[1])
        elif kind == 'ineq':
            used_ineqs.add(j[1])
        elif kind == 'diseq':
            used_diseqs.add(j[1])

    # Include any variable occurring in any used hypothesis (e.g. a 2-var SOS box)!
    all_needed_vars = set(vars_list)
    for i in used_eqs:
        all_needed_vars.update(poly.variables(eqs[i]))
    for j in used_ineqs:
        all_needed_vars.update(poly.variables(ineqs[j]))
    for k in used_diseqs:
        all_needed_vars.update(poly.variables(diseqs[k]))
    for d in used_disjs:
        all_needed_vars.add(disjs[d]['var'])
    emit_vars = sorted(all_needed_vars)
    names = {v: f'x{i}' for i, v in enumerate(emit_vars)}

    used_eqs = sorted(used_eqs)
    used_ineqs = sorted(used_ineqs)
    used_diseqs = sorted(used_diseqs)
    used_disjs = sorted(used_disjs)
    eq_map = {orig: k for k, orig in enumerate(used_eqs)}
    ineq_map = {orig: k for k, orig in enumerate(used_ineqs)}
    diseq_map = {orig: k for k, orig in enumerate(used_diseqs)}
    disj_map = {orig: k for k, orig in enumerate(used_disjs)}

    hyps = []
    intro_names = []
    for k, orig in enumerate(used_eqs):
        hyps.append(f'({poly.to_lean(eqs[orig], names)} = 0)')
        intro_names.append(f'heq{k}')
    for k, orig in enumerate(used_ineqs):
        hyps.append(f'((0 : ℤ) ≤ {poly.to_lean(ineqs[orig], names)})')
        intro_names.append(f'hin{k}')
    for k, orig in enumerate(used_diseqs):
        hyps.append(f'({poly.to_lean(diseqs[orig], names)} ≠ 0)')
        intro_names.append(f'hneq{k}')
    for k, orig in enumerate(used_disjs):
        d = disjs[orig]
        vn = names[d['var']]
        alts = ' ∨ '.join(f'{vn} = ({c} : ℤ)' for c in d['values'])
        hyps.append(f'({alts})')
        intro_names.append(f'hdj{k}')

    vdecl = ' '.join(names[v] for v in emit_vars)
    prop = f'∀ {vdecl} : ℤ, ' + ''.join(f'{h} → ' for h in hyps) + 'False'
    lines = [f'intro {" ".join([names[v] for v in emit_vars] + intro_names)}']

    # Derive `lo ≤ xv ∧ xv ≤ hi` for any SOS-boxed variable actually used in a core domain clause.
    for v in sorted(used_dom_vars):
        dom = domains[v]
        if dom['kind'] == 'sos_box':
            sb = dom['sos']
            vn = names[v]
            a, B_av, B, M, K = sb['a'], sb['B_av'], sb['bound'], sb['M'], sb['K']
            S_expr = algebraic_cert._emit_sq_sum(sb['squares'], names)
            if sb['source_kind'] == 'eq':
                hn = f'heq{eq_map[sb["source_idx"]]}'
                lines += [
                    f'have hbox_{vn} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'  have hS : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'  have hid : (({a} : ℤ) * {vn}) ^ 2 + ({S_expr}) = ({M} : ℤ) := by',
                    f'    linear_combination ({K * sb["sign"]} : ℤ) * {hn}',
                    f'  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    '  omega',
                ]
            else:
                hn = f'hin{ineq_map[sb["source_idx"]]}'
                g_str = poly.to_lean(ineqs[sb['source_idx']], names)
                lines += [
                    f'have hbox_{vn} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'  have hS : (0 : ℤ) ≤ ({K} : ℤ) * ({g_str}) + ({S_expr}) := by',
                    f'    have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'    linarith only [{hn}, hsq]',
                    f'  have hid : (({a} : ℤ) * {vn}) ^ 2 + (({K} : ℤ) * ({g_str}) + ({S_expr})) = ({M} : ℤ) := by ring',
                    f'  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    '  omega',
                ]

    match_arms = []
    for (v, a), aid in sorted(atom_id.items(), key=lambda kv: kv[1]):
        match_arms.append(f'  | {aid} => decide ({names[v]} = ({a} : ℤ))')
    match_arms.append('  | _ => false')
    lines.append('let α : Nat → Bool := fun k => match k with')
    lines += match_arms

    lines.append(f'let f : List (List Adynatos.Lrat.Lit) := {format_lrat_formula(clauses)}')
    lines.append(f'let steps : List Adynatos.Lrat.Step := {format_lrat_steps(steps)}')
    lines.append('have hunsat : Adynatos.Lrat.checkLrat f steps = true := by decide +kernel')
    lines.append('have hsat : Adynatos.Lrat.evalFormula α f = true := by')
    lines.append('  unfold f')
    for cl, just in zip(clauses, clause_just):
        lines.append('  apply Adynatos.Lrat.evalFormula_cons')
        kind = just[0]
        if kind == 'domain':
            v = just[1]
            dom = domains[v]
            vn = names[v]
            vals = dom['vals']
            if dom['kind'] == 'disj':
                orig_vals = disjs[dom['disj_idx']]['values']
                hn = f'hdj{disj_map[dom["disj_idx"]]}'
                arms = ' | '.join(f'hd_{i}' for i in range(len(orig_vals)))
                lines.append(f'  · rcases {hn} with {arms}')
                for i, a in enumerate(orig_vals):
                    aid = atom_id[(v, a)]
                    lines.append(f'    · exact Adynatos.Lrat.evalClause_pos_eq (k := {aid}) (by decide) (by decide) rfl hd_{i}')
            else:
                alts = ' ∨ '.join(f'{vn} = ({a} : ℤ)' for a in vals)
                arms = ' | '.join(f'hd_{i}' for i in range(len(vals)))
                lines.append(f'  · have hmem : {alts} := by omega')
                lines.append(f'    rcases hmem with {arms}')
                for i, a in enumerate(vals):
                    aid = atom_id[(v, a)]
                    lines.append(f'    · exact Adynatos.Lrat.evalClause_pos_eq (k := {aid}) (by decide) (by decide) rfl hd_{i}')
        elif kind == 'amo':
            _, v, a1, a2 = just
            lines.append(f'  · exact Adynatos.Lrat.evalClause_amo (by decide) (by decide) (by decide : ({a1} : ℤ) ≠ {a2}) rfl rfl')
        else:
            _, orig_idx, pairs = just
            if kind == 'eq':
                dis = f'norm_num at heq{eq_map[orig_idx]}'
            elif kind == 'ineq':
                dis = f'norm_num at hin{ineq_map[orig_idx]}'
            else:
                dis = f'exact hneq{diseq_map[orig_idx]} (by norm_num)'
            if not pairs:
                lines.append(f'  · exfalso; {dis}')
            else:
                term = _emit_neg_tuple(pairs, atom_id, names, dis)
                lines.append(f'  · exact {term}')
    lines.append('  exact Adynatos.Lrat.evalFormula_nil α')
    lines.append('exact Adynatos.Lrat.lrat_unsat f steps hunsat α hsat')
    return prop, '\n'.join(lines)


# ---------------------------------------------------------------------------
# Standalone CLI for CNF / Graph Coloring / Pigeonhole LRAT certification
# ---------------------------------------------------------------------------

def _case_to_cnf(spec):
    kind = spec.get('kind', 'cnf')
    if kind == 'cnf':
        clauses = spec['clauses']
        num_vars = spec.get('num_vars') or max((abs(l) for c in clauses for l in c), default=0)
        return num_vars, clauses
    if kind == 'graph_coloring':
        return encode_graph_coloring(spec['vertices'], spec['edges'], spec['colors'])
    if kind == 'pigeonhole':
        return encode_pigeonhole(spec['pigeons'], spec['holes'])
    raise ValueError(f'unsupported lrat case kind {kind!r}')


def certify_cases(cases, out, *, check_lean=True):
    """Solve a dict `{name: spec}` of SAT/CSP cases and certify UNSAT proofs in Lean + Nanoda."""
    import leanpipe
    root = Path(__file__).resolve().parent.parent
    results = {}
    proved = []
    for name, spec in cases.items():
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name):
            raise ValueError(f'invalid case name {name!r}')
        num_vars, clauses = _case_to_cnf(spec)
        status, payload = solve_cnf_lrat(num_vars, clauses)
        if status == 'UNSAT':
            results[name] = dict(status='PROVED', num_vars=num_vars, clauses=clauses, steps=payload,
                                 theorem=f'AdynatosLrat_{name}')
            proved.append(name)
        elif status == 'SAT':
            results[name] = dict(status='SAT', num_vars=num_vars, model=payload)
        else:
            results[name] = dict(status='UNKNOWN', num_vars=num_vars)

    audit = dict(proved=len(proved), total=len(cases), results={
        k: {fk: fv for fk, fv in v.items() if fk not in ('clauses', 'steps')}
        for k, v in results.items()
    })
    if not check_lean:
        out.mkdir(parents=True, exist_ok=True)
        leanpipe.write_json(out / 'audit.json', audit)
        return audit

    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        src = Path(tmp)
        shutil.copyfile(root / 'lean' / 'Lrat.lean', src / 'Lrat.lean')
        lines = ['import Lrat', 'set_option maxHeartbeats 0', '']
        roots = []
        for name in proved:
            r = results[name]
            thm = r['theorem']
            roots.append(thm)
            f_str = format_lrat_formula(r['clauses'])
            s_str = format_lrat_steps(r['steps'])
            lines += [
                f'theorem {thm} : ∀ α : Nat → Bool, ¬ Adynatos.Lrat.evalFormula α {f_str} :=',
                f'  Adynatos.Lrat.lrat_unsat {f_str} {s_str} (by decide +kernel)',
                f'#print axioms {thm}',
                '',
            ]
        (src / 'Claims.lean').write_text('\n'.join(lines))
        if roots:
            rep = leanpipe.replay(src, [], roots, True, libraries=['Lrat'], cached_libraries=True)
            audit.update(rep)
        else:
            audit.update(roots=[], lean='NO_CLAIMS', nanoda='NO_CLAIMS')
        leanpipe.write_json(src / 'audit.json', audit)
        leanpipe.publish(src, out)
    return audit


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cases', type=Path, required=True, help='JSON dict of CNF/CSP cases')
    ap.add_argument('--out', type=Path, required=True, help='fresh output directory')
    ap.add_argument('--no-lean', action='store_true', help='skip Lean and Nanoda certification')
    args = ap.parse_args()
    report = certify_cases(json.loads(args.cases.read_text()), args.out.resolve(),
                           check_lean=not args.no_lean)
    print(report['proved'], 'PROVED /', report['total'], 'total.')
