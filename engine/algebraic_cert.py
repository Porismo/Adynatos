"""Certified Farkas / Chvatal-Gomory ILP, Buchberger Nullstellensatz, and exact LDL^T SOS engine.

Every refutation and bounding box emitted by this module is self-verified over exact integers
in Python and translated into a kernel-checked Lean proof using `lean/AlgebraicCert.lean`
(zero sorry, zero extra axioms, zero native_decide).
"""
from collections import Counter
from fractions import Fraction
import heapq
from itertools import product
from math import floor, gcd, isqrt, lcm

import poly

MAX_SIMPLEX_ITERS = 600
MAX_CG_ROUNDS = 6
MAX_BB_NODES = 48
MAX_BB_DEPTH = 8
MAX_GB_DEG = 6
MAX_GB_BASIS = 40
MAX_GB_SPOLYS = 200
MAX_SOS_VARS = 16


# ---------------------------------------------------------------------------
# Exact Fraction Two-Phase Simplex (with Bland's rule)
# ---------------------------------------------------------------------------

def _lcm_denoms(vals):
    d = 1
    for v in vals:
        d = lcm(d, v.denominator)
    return d


def _pivot(tab, row, col):
    piv = tab[row][col]
    inv = Fraction(1) / piv
    tab[row] = [x * inv for x in tab[row]]
    for i, r in enumerate(tab):
        if i == row:
            continue
        f = r[col]
        if f:
            r[:] = [a - f * b for a, b in zip(r, tab[row])]


def _solve_lp_phase1(vars_list, eqs, ineqs):
    """Exact rational LP feasibility for `eqs = 0` and `ineqs >= 0`.

    Returns:
      ('INFEASIBLE', eq_mults, ineq_mults, neg_const)
          exact integer multipliers (`ineq_mults >= 0`) with
          `sum eq_mults[i]*eqs[i] + sum ineq_mults[j]*ineqs[j] = -neg_const` (`neg_const > 0`),
      ('FEASIBLE', point_dict, tableau_info)
          exact rational point `{v: Fraction}` and simplex tableau for CG cut extraction,
      or ('ABORT', None, None) if iteration limit is exceeded.
    """
    n = len(vars_list)
    vidx = {v: i for i, v in enumerate(vars_list)}

    # Build constraints in the form `a^T x + s = b` (i.e. `b - a^T x = s >= 0`).
    # Each inequality `g(x) = c0 + a^T x >= 0` becomes `(-a)^T x + s = c0`.
    # Each equation `e(x) = c0 + a^T x = 0` becomes two inequalities `e >= 0` and `-e >= 0`.
    rows = []
    tags = []  # ('ineq', j) | ('eq+', i) | ('eq-', i)
    for j, g in enumerate(ineqs):
        coeffs, c0 = poly.linear_parts(g)
        a = [-Fraction(coeffs.get(v, 0)) for v in vars_list]
        rows.append((a, Fraction(c0)))
        tags.append(('ineq', j))
    for i, e in enumerate(eqs):
        coeffs, c0 = poly.linear_parts(e)
        a = [-Fraction(coeffs.get(v, 0)) for v in vars_list]
        rows.append((a, Fraction(c0)))
        tags.append(('eq+', i))
        rows.append(([-x for x in a], -Fraction(c0)))
        tags.append(('eq-', i))

    m = len(rows)
    if m == 0:
        return 'FEASIBLE', {v: Fraction(0) for v in vars_list}, None

    # Columns: x_0^+, x_0^-, ..., x_{n-1}^+, x_{n-1}^-, s_0, ..., s_{m-1}, art_0, ..., art_{k-1}, RHS.
    art_rows = [i for i, (_, b) in enumerate(rows) if b < 0]
    n_x = 2 * n
    n_s = m
    n_art = len(art_rows)
    n_cols = n_x + n_s + n_art

    tab = []
    basis = []
    art_pos = {r: idx for idx, r in enumerate(art_rows)}
    for i, (a, b) in enumerate(rows):
        row = [Fraction(0)] * (n_cols + 1)
        sign = -1 if b < 0 else 1
        for r in range(n):
            row[2 * r] = sign * a[r]
            row[2 * r + 1] = -sign * a[r]
        row[n_x + i] = Fraction(sign)
        if b < 0:
            col_art = n_x + n_s + art_pos[i]
            row[col_art] = Fraction(1)
            basis.append(col_art)
        else:
            basis.append(n_x + i)
        row[-1] = sign * b
        tab.append(row)

    # Objective row (last row): minimize sum(art), so row encodes `z - sum(art) = 0`,
    # after eliminating basic artificials: `z + sum(c_bar_j * x_j) = v*` where we seek
    # entering col with `c_bar_j < 0` (so `obj[j] < 0` improves objective; at opt `obj[j] >= 0`).
    obj = [Fraction(0)] * (n_cols + 1)
    for idx in range(n_art):
        obj[n_x + n_s + idx] = Fraction(1)
    for r in art_rows:
        obj = [o - t for o, t in zip(obj, tab[r])]
    tab.append(obj)

    # Simplex loop with Bland's rule.
    for _ in range(MAX_SIMPLEX_ITERS):
        enter = None
        for j in range(n_cols):
            if tab[-1][j] < 0:
                enter = j
                break
        if enter is None:
            break
        leave = None
        best_ratio = None
        for i in range(m):
            a_ie = tab[i][enter]
            if a_ie > 0:
                ratio = tab[i][-1] / a_ie
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[i] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = i
        if leave is None:
            return 'ABORT', None, None
        _pivot(tab, leave, enter)
        basis[leave] = enter
    else:
        return 'ABORT', None, None

    # Optimal Phase-1 objective value is `-tab[-1][-1]` because `obj = sum(art) - sum(art_rows)`.
    # Wait: check sign! Initially `obj = sum(art) - sum(row_r)` where `row_r` has RHS `-b_r > 0`,
    # so `obj[-1] = -sum(-b_r) < 0`, and `obj` represents `0 + sum(obj[j]*z_j) = obj[-1] + sum(art)`.
    # Thus `sum(art) = -obj[-1] + sum(obj[j]*z_j)`!
    val = -tab[-1][-1]
    if val > 0:
        # Extract Farkas multipliers from slack reduced costs `tab[-1][n_x + i] >= 0`.
        slacks = [tab[-1][n_x + i] for i in range(m)]
        if any(s < 0 for s in slacks):
            return 'ABORT', None, None
        den = _lcm_denoms(slacks + [val])
        eq_mults = [0] * len(eqs)
        ineq_mults = [0] * len(ineqs)
        for tag, s in zip(tags, slacks):
            si = int(s * den)
            if not si:
                continue
            kind, idx = tag
            if kind == 'ineq':
                ineq_mults[idx] += si
            elif kind == 'eq+':
                eq_mults[idx] += si
            else:
                eq_mults[idx] -= si
        neg_const = int(val * den)
        g = gcd(neg_const, *(abs(x) for x in eq_mults), *(abs(x) for x in ineq_mults))
        if g > 1:
            eq_mults = [x // g for x in eq_mults]
            ineq_mults = [x // g for x in ineq_mults]
            neg_const //= g
        # Exact self-verification of the Farkas identity.
        acc = {}
        for mult, e in zip(eq_mults, eqs):
            if mult:
                acc = poly.add(acc, poly.scale(e, mult))
        for mult, gi in zip(ineq_mults, ineqs):
            if mult:
                acc = poly.add(acc, poly.scale(gi, mult))
        if neg_const > 0 and all(u >= 0 for u in ineq_mults) and acc == poly.const(-neg_const):
            return 'INFEASIBLE', eq_mults, ineq_mults, neg_const
        return 'ABORT', None, None

    # Feasible: read off primal solution `x*`.
    z = [Fraction(0)] * n_cols
    for i, bcol in enumerate(basis):
        z[bcol] = tab[i][-1]
    pt = {v: z[2 * r] - z[2 * r + 1] for r, v in enumerate(vars_list)}
    info = dict(tab=tab[:-1], basis=basis, tags=tags, n_x=n_x, n_s=n_s, n_cols=n_cols, vars=vars_list)
    return 'FEASIBLE', pt, info


def _extract_cg_cuts(info, eqs, ineqs):
    """Extract exact Chvatal-Gomory rounding cuts from a feasible simplex tableau.

    Each returned cut is `(eq_mults, ineq_mults, m_div, L_poly, c_const, cut_poly)` where:
      - `sum eq_mults[i]*eqs[i] + sum ineq_mults[j]*ineqs[j] = m_div * L_poly + c_const`,
      - `ineq_mults >= 0`, `m_div > 1`, `c_const % m_div != 0`,
      - `cut_poly = L_poly + (c_const // m_div)` (floor division, valid over integers).
    """
    if info is None:
        return []
    tab = info['tab']
    basis = info['basis']
    tags = info['tags']
    n_x = info['n_x']
    n_s = info['n_s']
    n_vars = n_x // 2
    cuts = []
    seen = set()

    for row_idx, bcol in enumerate(basis):
        if bcol >= n_x:
            continue
        rhs = tab[row_idx][-1]
        if rhs.denominator == 1:
            continue
        row = tab[row_idx]
        # Free variables must have integral coefficients in this row (or cancel via x+ - x-).
        x_ok = True
        for r in range(n_vars):
            c_plus = row[2 * r]
            c_minus = row[2 * r + 1]
            # Wait: `x_r = x_r^+ - x_r^-`. If basic, one of them is 1 and the other is -1.
            # In general, row is valid as an identity in free `x_r` iff `c_plus + c_minus == 0`
            # and `c_plus` is integral!
            if c_plus + c_minus != 0 or c_plus.denominator != 1:
                x_ok = False
                break
        if not x_ok:
            continue
        # Try both row and -row to get valid nonnegative fractional parts on slacks.
        for sgn in (1, -1):
            frac_slacks = []
            for i in range(n_s):
                coef = sgn * row[n_x + i]
                f = coef - floor(coef)
                frac_slacks.append(f)
            if not any(frac_slacks):
                continue
            den = _lcm_denoms(frac_slacks)
            if den <= 1:
                continue
            eq_mults = [0] * len(eqs)
            ineq_mults = [0] * len(ineqs)
            for tag, f in zip(tags, frac_slacks):
                fi = int(f * den)
                if not fi:
                    continue
                kind, idx = tag
                if kind == 'ineq':
                    ineq_mults[idx] += fi
                elif kind == 'eq+':
                    eq_mults[idx] += fi
                else:
                    eq_mults[idx] -= fi
            acc = {}
            for mult, e in zip(eq_mults, eqs):
                if mult:
                    acc = poly.add(acc, poly.scale(e, mult))
            for mult, gi in zip(ineq_mults, ineqs):
                if mult:
                    acc = poly.add(acc, poly.scale(gi, mult))
            coeffs, c0 = poly.linear_parts(acc)
            if not coeffs:
                continue
            m_div = gcd(*coeffs.values())
            if m_div <= 1 or c0 % m_div == 0:
                continue
            L_poly = {((v, 1),): c // m_div for v, c in coeffs.items()}
            new_c = c0 // m_div  # Python // is floor division, matching Int.ediv for m_div > 0!
            cut_poly = poly.add(L_poly, poly.const(new_c))
            key = tuple(sorted(cut_poly.items()))
            if key in seen:
                continue
            seen.add(key)
            cuts.append(dict(
                eq_mults=eq_mults, ineq_mults=ineq_mults,
                m=m_div, L=L_poly, c=c0, cut=cut_poly,
            ))
    return cuts


def _extract_direct_gcd_cuts(eqs, ineqs):
    """Also catch single-constraint GCD tightenings like `2x + 2y - 1 >= 0` -> `x + y - 1 >= 0`."""
    cuts = []
    seen = set()
    for j, g in enumerate(ineqs):
        coeffs, c0 = poly.linear_parts(g)
        if not coeffs:
            continue
        m_div = gcd(*coeffs.values())
        if m_div > 1 and c0 % m_div != 0:
            L_poly = {((v, 1),): c // m_div for v, c in coeffs.items()}
            cut_poly = poly.add(L_poly, poly.const(c0 // m_div))
            key = tuple(sorted(cut_poly.items()))
            if key not in seen:
                seen.add(key)
                im = [0] * len(ineqs)
                im[j] = 1
                cuts.append(dict(eq_mults=[0] * len(eqs), ineq_mults=im,
                                 m=m_div, L=L_poly, c=c0, cut=cut_poly))
    for i, e in enumerate(eqs):
        coeffs, c0 = poly.linear_parts(e)
        if not coeffs:
            continue
        m_div = gcd(*coeffs.values())
        if m_div > 1 and c0 % m_div != 0:
            # `m_div * L + c0 = 0` is immediately impossible! Emit as two cuts or mod contradiction.
            for sgn in (1, -1):
                L_poly = {((v, 1),): (sgn * c) // m_div for v, c in coeffs.items()}
                c_s = sgn * c0
                cut_poly = poly.add(L_poly, poly.const(c_s // m_div))
                key = tuple(sorted(cut_poly.items()))
                if key not in seen:
                    seen.add(key)
                    em = [0] * len(eqs)
                    em[i] = sgn
                    cuts.append(dict(eq_mults=em, ineq_mults=[0] * len(ineqs),
                                     m=m_div, L=L_poly, c=c_s, cut=cut_poly))
    return cuts


def _remap_ilp_tree(tree, eq_map, ineq_map, n_eq_out, n_ineq_out):
    """Remap equation and inequality indices in an ILP proof tree."""
    kind = tree['kind']
    if kind == 'const_eq':
        return dict(kind='const_eq', eq_pos=eq_map[tree['eq_pos']], c=tree['c'])
    if kind == 'farkas':
        em = [0] * n_eq_out
        for i, v in enumerate(tree['eq_mults']):
            if v:
                em[eq_map[i]] = v
        im = [0] * n_ineq_out
        for j, v in enumerate(tree['ineq_mults']):
            if v:
                im[ineq_map[j]] = v
        return dict(kind='farkas', eq_mults=em, ineq_mults=im, neg_const=tree['neg_const'])
    if kind == 'cg':
        cur_ineq_map = dict(ineq_map)
        cur_n = n_ineq_out
        new_cuts = []
        base_in = tree['_base_n']
        for r, cut in enumerate(tree['cuts']):
            em = [0] * n_eq_out
            for i, v in enumerate(cut['eq_mults']):
                if v:
                    em[eq_map[i]] = v
            im = [0] * cur_n
            for j, v in enumerate(cut['ineq_mults']):
                if v:
                    im[cur_ineq_map[j]] = v
            new_cuts.append(dict(cut, eq_mults=em, ineq_mults=im))
            cur_ineq_map[base_in + r] = cur_n
            cur_n += 1
        child = _remap_ilp_tree(tree['child'], eq_map, cur_ineq_map, n_eq_out, cur_n)
        return dict(kind='cg', cuts=new_cuts, child=child, _base_n=n_ineq_out) if new_cuts else child
    if kind == 'branch':
        base_in = tree['_base_n']
        sub_map = dict(ineq_map)
        sub_map[base_in] = n_ineq_out
        left = _remap_ilp_tree(tree['left'], eq_map, sub_map, n_eq_out, n_ineq_out + 1)
        right = _remap_ilp_tree(tree['right'], eq_map, sub_map, n_eq_out, n_ineq_out + 1)
        return dict(kind='branch', var=tree['var'], k=tree['k'], left=left, right=right, _base_n=n_ineq_out)
    raise ValueError(f'unknown ilp tree node {kind!r}')


def _prune_ilp_tree(tree, n_base_ineqs):
    """Backward support tracing: drop dead CG cuts and compute minimal `(used_eqs, used_ineqs)`."""
    kind = tree['kind']
    if kind == 'const_eq':
        return tree, {tree['eq_pos']}, set()
    if kind == 'farkas':
        ue = {i for i, v in enumerate(tree['eq_mults']) if v}
        ui = {j for j, v in enumerate(tree['ineq_mults']) if v}
        return tree, ue, ui
    if kind == 'branch':
        lt, lue, lui = _prune_ilp_tree(tree['left'], n_base_ineqs + 1)
        rt, rue, rui = _prune_ilp_tree(tree['right'], n_base_ineqs + 1)
        ue = lue | rue
        ui = {j for j in (lui | rui) if j < n_base_ineqs}
        return dict(kind='branch', var=tree['var'], k=tree['k'], left=lt, right=rt, _base_n=n_base_ineqs), ue, ui
    if kind == 'cg':
        cuts = tree['cuts']
        k = len(cuts)
        ch, ue, ui = _prune_ilp_tree(tree['child'], n_base_ineqs + k)
        ue = set(ue)
        ui = set(ui)
        keep_flags = [False] * k
        for r in range(k - 1, -1, -1):
            if (n_base_ineqs + r) in ui:
                keep_flags[r] = True
                cut = cuts[r]
                for i, v in enumerate(cut['eq_mults']):
                    if v:
                        ue.add(i)
                for j, v in enumerate(cut['ineq_mults']):
                    if v:
                        ui.add(j)
        kept = [cuts[r] for r in range(k) if keep_flags[r]]
        base_ui = {j for j in ui if j < n_base_ineqs}
        if len(kept) == k:
            return dict(kind='cg', cuts=cuts, child=ch, _base_n=n_base_ineqs), ue, base_ui
        # Remap `ch` and kept cuts to drop dead cut slots cleanly!
        eq_id = {i: i for i in ue}
        n_eq_id = (max(ue) + 1) if ue else 0
        ineq_map = {j: j for j in range(n_base_ineqs)}
        cur_n = n_base_ineqs
        new_cuts = []
        for r in range(k):
            if not keep_flags[r]:
                continue
            cut = cuts[r]
            im = [0] * cur_n
            for j, v in enumerate(cut['ineq_mults']):
                if v:
                    im[ineq_map[j]] = v
            new_cuts.append(dict(cut, ineq_mults=im))
            ineq_map[n_base_ineqs + r] = cur_n
            cur_n += 1
        ch_remapped = _remap_ilp_tree(ch, eq_id, ineq_map, n_eq_id, cur_n)
        if not new_cuts:
            return ch_remapped, ue, base_ui
        return dict(kind='cg', cuts=new_cuts, child=ch_remapped, _base_n=n_base_ineqs), ue, base_ui
    raise ValueError(f'unknown ilp tree node {kind!r}')


def _finalize_ilp(eq_indices, ineq_indices, tree):
    """Prune dead CG cuts and unused equations/inequalities from an ILP proof tree."""
    pruned, used_e, used_i = _prune_ilp_tree(tree, len(ineq_indices))
    kept_e = sorted(used_e)
    kept_i = sorted(used_i)
    eq_map = {old: new for new, old in enumerate(kept_e)}
    ineq_map = {old: new for new, old in enumerate(kept_i)}
    # Ensure every node has `_base_n` set before final remap? `_prune_ilp_tree` set it on all cg/branch!
    # Wait: if `_prune_ilp_tree` called `_remap_ilp_tree` internally, tag `_base_n` inside `_remap_ilp_tree` too!
    def _tag_base(node, base_n):
        k = node['kind']
        if k == 'cg':
            node['_base_n'] = base_n
            _tag_base(node['child'], base_n + len(node['cuts']))
        elif k == 'branch':
            node['_base_n'] = base_n
            _tag_base(node['left'], base_n + 1)
            _tag_base(node['right'], base_n + 1)
    _tag_base(pruned, len(ineq_indices))
    final_tree = _remap_ilp_tree(pruned, eq_map, ineq_map, len(kept_e), len(kept_i))
    return dict(
        kind='ilp',
        eq_indices=[eq_indices[i] for i in kept_e],
        ineq_indices=[ineq_indices[j] for j in kept_i],
        tree=final_tree,
    )


def prove_ilp(vars_list, eqs, ineqs, *, max_bb_nodes=MAX_BB_NODES, max_bb_depth=MAX_BB_DEPTH):
    """Prove integer infeasibility of linear `eqs = 0, ineqs >= 0` using Farkas + CG cuts + B&B.

    Returns a certified proof tree dict, or None if feasible / inconclusive.
    """
    lin_eqs = [(i, e) for i, e in enumerate(eqs) if poly.is_linear(e)]
    lin_ineqs = [(j, g) for j, g in enumerate(ineqs) if poly.is_linear(g)]
    if not lin_eqs and not lin_ineqs:
        return None
    eq_indices = [i for i, _ in lin_eqs]
    ineq_indices = [j for j, _ in lin_ineqs]
    eq_polys = [e for _, e in lin_eqs]
    ineq_polys = [g for _, g in lin_ineqs]

    # Quick check for constant contradiction.
    for idx, e in zip(eq_indices, eq_polys):
        if poly.degree(e) == 0 and e:
            c = e[()]
            return dict(kind='ilp', eq_indices=eq_indices, ineq_indices=ineq_indices,
                        tree=dict(kind='const_eq', eq_pos=eq_indices.index(idx), c=c))
    for idx, g in zip(ineq_indices, ineq_polys):
        if poly.degree(g) == 0 and g.get((), 0) < 0:
            im = [0] * len(ineq_polys)
            im[ineq_indices.index(idx)] = 1
            return dict(kind='ilp', eq_indices=eq_indices, ineq_indices=ineq_indices,
                        tree=dict(kind='farkas', eq_mults=[0] * len(eq_polys),
                                  ineq_mults=im, neg_const=-g[()]))

    used_vars = sorted({v for p in eq_polys + ineq_polys for v in poly.variables(p)})
    budget = [max_bb_nodes]

    def solve_node(cur_ineqs, depth):
        if budget[0] <= 0:
            return None
        budget[0] -= 1
        cuts_log = []
        work_ineqs = list(cur_ineqs)

        # Direct GCD cuts before simplex.
        direct = _extract_direct_gcd_cuts(eq_polys, work_ineqs)
        if direct:
            seen_polys = {tuple(sorted(g.items())) for g in work_ineqs}
            for cut in direct:
                key = tuple(sorted(cut['cut'].items()))
                if key not in seen_polys:
                    seen_polys.add(key)
                    cuts_log.append(cut)
                    work_ineqs.append(cut['cut'])

        for _ in range(MAX_CG_ROUNDS):
            res = _solve_lp_phase1(used_vars, eq_polys, work_ineqs)
            if res[0] == 'INFEASIBLE':
                _, em, im, nc = res
                leaf = dict(kind='farkas', eq_mults=em, ineq_mults=im, neg_const=nc)
                return dict(kind='cg', cuts=cuts_log, child=leaf) if cuts_log else leaf
            if res[0] == 'ABORT':
                return None
            _, pt, info = res
            frac_vars = [v for v in used_vars if pt[v].denominator != 1]
            if not frac_vars:
                # Integral solution satisfies all linear constraints!
                return None
            new_cuts = _extract_cg_cuts(info, eq_polys, work_ineqs)
            seen_polys = {tuple(sorted(g.items())) for g in work_ineqs}
            added = 0
            for cut in new_cuts:
                key = tuple(sorted(cut['cut'].items()))
                if key not in seen_polys:
                    seen_polys.add(key)
                    cuts_log.append(cut)
                    work_ineqs.append(cut['cut'])
                    added += 1
            if not added:
                break

        # Final LP check after CG rounds.
        res = _solve_lp_phase1(used_vars, eq_polys, work_ineqs)
        if res[0] == 'INFEASIBLE':
            _, em, im, nc = res
            leaf = dict(kind='farkas', eq_mults=em, ineq_mults=im, neg_const=nc)
            return dict(kind='cg', cuts=cuts_log, child=leaf) if cuts_log else leaf
        if res[0] == 'ABORT':
            return None
        _, pt, _ = res
        frac_vars = [v for v in used_vars if pt[v].denominator != 1]
        if not frac_vars or depth >= max_bb_depth:
            return None

        # Pick most fractional variable (closest to 0.5).
        v = min(frac_vars, key=lambda u: abs((pt[u] - floor(pt[u])) - Fraction(1, 2)))
        k = floor(pt[v])
        left_ineq = poly.sub(poly.const(k), poly.var(v))          # k - v >= 0  (v <= k)
        right_ineq = poly.sub(poly.var(v), poly.const(k + 1))     # v - (k+1) >= 0 (v >= k+1)
        left_tree = solve_node(work_ineqs + [left_ineq], depth + 1)
        if left_tree is None:
            return None
        right_tree = solve_node(work_ineqs + [right_ineq], depth + 1)
        if right_tree is None:
            return None
        branch = dict(kind='branch', var=v, k=k, left=left_tree, right=right_tree)
        return dict(kind='cg', cuts=cuts_log, child=branch) if cuts_log else branch

    tree = solve_node(ineq_polys, 0)
    if tree is None:
        return None
    return _finalize_ilp(eq_indices, ineq_indices, tree)


# ---------------------------------------------------------------------------
# Degree-bounded Exact Buchberger / Nullstellensatz (arbitrary vars/degree)
# ---------------------------------------------------------------------------

def _q_clean(p):
    return {m: c for m, c in p.items() if c}


def _q_add(p, q, s=Fraction(1)):
    out = dict(p)
    for m, c in q.items():
        v = out.get(m, Fraction(0)) + s * c
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def _q_mul_term(p, m_mul, c_mul):
    if not c_mul or not p:
        return {}
    return {poly._mul_mono(m, m_mul): c * c_mul for m, c in p.items()}


def _grevlex_key(m, var_rank):
    deg = poly.mono_degree(m)
    vec = [0] * len(var_rank)
    for v, e in m:
        vec[var_rank[v]] = e
    return (deg, tuple(-x for x in reversed(vec)))


def _lt(p, var_rank):
    m = max(p.keys(), key=lambda x: _grevlex_key(x, var_rank))
    return m, p[m]


def _mono_div(a, b):
    """If monomial `b` divides `a`, return `a / b`, else None."""
    da = dict(a)
    for v, e in b:
        if da.get(v, 0) < e:
            return None
        rem = da[v] - e
        if rem:
            da[v] = rem
        else:
            del da[v]
    return tuple(sorted(da.items()))


def _mono_lcm(a, b):
    out = dict(a)
    for v, e in b:
        if e > out.get(v, 0):
            out[v] = e
    return tuple(sorted(out.items()))


def _mono_coprime(a, b):
    sa = {v for v, _ in a}
    return all(v not in sa for v, _ in b)


def _reduce_with_cofactors(f, cof, basis, var_rank):
    """Reduce `(f, cof)` modulo `basis`, maintaining `f == sum cof[i]*orig[i]`."""
    f = dict(f)
    cof = [dict(c) for c in cof]
    rem = {}
    steps = 0
    while f and steps < 400:
        steps += 1
        lm, lc = _lt(f, var_rank)
        reduced = False
        for g, gcof, glm, glc in basis:
            q_mono = _mono_div(lm, glm)
            if q_mono is not None:
                factor = lc / glc
                f = _q_add(f, _q_mul_term(g, q_mono, factor), Fraction(-1))
                for i in range(len(cof)):
                    if gcof[i]:
                        cof[i] = _q_add(cof[i], _q_mul_term(gcof[i], q_mono, factor), Fraction(-1))
                reduced = True
                break
        if not reduced:
            rem[lm] = lc
            del f[lm]
    return _q_clean(rem), [_q_clean(c) for c in cof]


def prove_nullstellensatz(eqs, *, max_deg=MAX_GB_DEG, max_basis=MAX_GB_BASIS,
                          max_spolys=MAX_GB_SPOLYS):
    """Degree-bounded Buchberger Nullstellensatz refutation for `eqs = 0`.

    Also detects integer modular contradictions `sum Q_i * eq_i = m * R + r` (`m > 1`, `r % m != 0`).
    Returns a certified plan dict or None.
    """
    if not eqs:
        return None
    # Quick single-equation constant or content contradiction.
    for i, e in enumerate(eqs):
        if poly.degree(e) == 0 and e:
            cofs = [{} for _ in eqs]
            cofs[i] = poly.const(1)
            return dict(kind='nullstellensatz', eq_indices=list(range(len(eqs))),
                        cofactors=cofs, const=e[()])
        c0 = e.get((), 0)
        rest = [c for m, c in e.items() if m]
        if rest:
            g = gcd(*rest)
            if g > 1 and c0 % g != 0:
                cofs = [{} for _ in eqs]
                cofs[i] = poly.const(1)
                R = {m: c // g for m, c in e.items() if m}
                return dict(kind='nullstellensatz_mod', eq_indices=list(range(len(eqs))),
                            cofactors=cofs, mod=g, R=R, rem=c0)

    if len(eqs) < 2:
        return None
    all_vars = sorted({v for e in eqs for v in poly.variables(e)})
    if not all_vars:
        return None
    var_rank = {v: i for i, v in enumerate(all_vars)}
    m = len(eqs)

    def _certify_elem(g, gcof):
        if not g:
            return None
        # Check constant hit: `g = c != 0`!
        if len(g) == 1 and () in g:
            den = _lcm_denoms([g[()]] + [c for q in gcof for c in q.values()])
            cofs_z = [{mo: int(c * den) for mo, c in q.items()} for q in gcof]
            c_z = int(g[()] * den)
            g_all = gcd(abs(c_z), *(abs(c) for q in cofs_z for c in q.values()))
            if g_all > 1:
                cofs_z = [{mo: c // g_all for mo, c in q.items()} for q in cofs_z]
                c_z //= g_all
            # Exact self-verification.
            acc = {}
            for q, e in zip(cofs_z, eqs):
                if q:
                    acc = poly.add(acc, poly.mul(q, e))
            if c_z != 0 and acc == poly.const(c_z):
                return dict(kind='nullstellensatz', eq_indices=list(range(m)),
                            cofactors=cofs_z, const=c_z)
        # Check integer modular contradiction after clearing denominators.
        den = _lcm_denoms(list(g.values()) + [c for q in gcof for c in q.values()])
        gz = {mo: int(c * den) for mo, c in g.items()}
        c0 = gz.get((), 0)
        nonconst = [abs(c) for mo, c in gz.items() if mo]
        if nonconst and c0:
            mod_g = gcd(*nonconst)
            if mod_g > 1 and c0 % mod_g != 0:
                cofs_z = [{mo: int(c * den) for mo, c in q.items()} for q in gcof]
                acc = {}
                for q, e in zip(cofs_z, eqs):
                    if q:
                        acc = poly.add(acc, poly.mul(q, e))
                R = {mo: c // mod_g for mo, c in gz.items() if mo}
                if acc == poly.add(poly.scale(R, mod_g), poly.const(c0)):
                    return dict(kind='nullstellensatz_mod', eq_indices=list(range(m)),
                                cofactors=cofs_z, mod=mod_g, R=R, rem=c0)
        return None

    basis = []
    for i, e in enumerate(eqs):
        if not e:
            continue
        fq = {mo: Fraction(c) for mo, c in e.items()}
        cof = [{} for _ in range(m)]
        cof[i] = {(): Fraction(1)}
        r, rcof = _reduce_with_cofactors(fq, cof, basis, var_rank)
        cert = _certify_elem(r, rcof)
        if cert is not None:
            return cert
        if r:
            lm, lc = _lt(r, var_rank)
            if poly.mono_degree(lm) <= max_deg:
                inv = Fraction(1) / lc
                r_monic = {mo: c * inv for mo, c in r.items()}
                rcof_monic = [{mo: c * inv for mo, c in q.items()} for q in rcof]
                basis.append((r_monic, rcof_monic, lm, Fraction(1)))

    pair_heap = []
    for i in range(len(basis)):
        for j in range(i + 1, len(basis)):
            L = _mono_lcm(basis[i][2], basis[j][2])
            dL = poly.mono_degree(L)
            if dL <= max_deg:
                heapq.heappush(pair_heap, (dL, i, j))
    done_pairs = set()
    processed = 0
    while pair_heap and len(basis) < max_basis and processed < max_spolys:
        # Process lowest-degree S-polynomial first via min-heap + Gebauer-Moller criteria.
        dL, i, j = heapq.heappop(pair_heap)
        gi, cofi, lmi, lci = basis[i]
        gj, cofj, lmj, lcj = basis[j]
        if _mono_coprime(lmi, lmj):
            done_pairs.add((i, j))
            continue
        L = _mono_lcm(lmi, lmj)
        # Gebauer-Moller Chain Criterion (Criterion B): skip if a third basis element k
        # divides L and both pairs (i, k) and (j, k) have already been handled.
        chain_skip = False
        for k in range(len(basis)):
            if k == i or k == j:
                continue
            if _mono_div(L, basis[k][2]) is not None:
                pik = (i, k) if i < k else (k, i)
                pjk = (j, k) if j < k else (k, j)
                if pik in done_pairs and pjk in done_pairs:
                    chain_skip = True
                    break
        done_pairs.add((i, j))
        if chain_skip:
            continue
        processed += 1
        qi = _mono_div(L, lmi)
        qj = _mono_div(L, lmj)
        spoly = _q_add(_q_mul_term(gi, qi, Fraction(1) / lci),
                       _q_mul_term(gj, qj, Fraction(1) / lcj), Fraction(-1))
        scof = [_q_add(_q_mul_term(cofi[k], qi, Fraction(1) / lci),
                       _q_mul_term(cofj[k], qj, Fraction(1) / lcj), Fraction(-1))
                for k in range(m)]
        r, rcof = _reduce_with_cofactors(spoly, scof, basis, var_rank)
        cert = _certify_elem(r, rcof)
        if cert is not None:
            return cert
        if not r:
            continue
        # Guard against coefficient explosion.
        if any(abs(c.numerator) > 10 ** 18 or c.denominator > 10 ** 12 for c in r.values()):
            continue
        lm, lc = _lt(r, var_rank)
        if poly.mono_degree(lm) > max_deg:
            continue
        inv = Fraction(1) / lc
        r_monic = {mo: c * inv for mo, c in r.items()}
        rcof_monic = [{mo: c * inv for mo, c in q.items()} for q in rcof]
        idx_new = len(basis)
        basis.append((r_monic, rcof_monic, lm, Fraction(1)))
        for k in range(idx_new):
            Lk = _mono_lcm(basis[k][2], lm)
            dLk = poly.mono_degree(Lk)
            if dLk <= max_deg:
                heapq.heappush(pair_heap, (dLk, k, idx_new))
    return None


# ---------------------------------------------------------------------------
# Exact Rational LDL^T Sum-of-Squares (SOS) + Positivstellensatz + Bounding Boxes
# ---------------------------------------------------------------------------

def ldlt_decompose(Q):
    """Exact Fraction LDL^T decomposition for a symmetric PSD matrix Q.

    Returns list of `(weight: Fraction, coeffs: list[Fraction])` with `weight > 0`
    such that `v^T Q v = sum weight * (coeffs . v)^2`, or None if Q is not PSD.
    """
    n = len(Q)
    A = [[Fraction(Q[i][j]) for j in range(n)] for i in range(n)]
    terms = []
    for k in range(n):
        d = A[k][k]
        if d < 0:
            return None
        if d == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)):
                return None
            continue
        row = [Fraction(0)] * n
        row[k] = Fraction(1)
        for j in range(k + 1, n):
            row[j] = A[k][j] / d
        terms.append((d, row))
        for i in range(k + 1, n):
            if row[i]:
                for j in range(i, n):
                    if row[j]:
                        A[i][j] -= d * row[i] * row[j]
                        A[j][i] = A[i][j]
    return terms


def _sos_from_gram(Q, basis_monos):
    """Decompose `basis^T Q basis` into exact integer `denom * P = sum w_i * L_i^2`, or None."""
    terms = ldlt_decompose(Q)
    if terms is None:
        return None
    # Clear denominators in each linear form L_i first, then across weights.
    raw = []
    for w, row in terms:
        rden = _lcm_denoms(row)
        L_poly = {}
        for mono, c in zip(basis_monos, row):
            ci = int(c * rden)
            if ci:
                L_poly[mono] = ci
        raw.append((w / (rden * rden), L_poly))
    wden = _lcm_denoms([w for w, _ in raw])
    squares = [(int(w * wden), L) for w, L in raw if L]
    g = gcd(wden, *(w for w, _ in squares)) if squares else wden
    if g > 1:
        wden //= g
        squares = [(w // g, L) for w, L in squares]
    return wden, squares


def sos_decompose_poly(p):
    """Try to write `denom * p = sum w_i * L_i^2 + C` (`denom > 0`, `w_i > 0`, `C >= 0`)
    for a degree-2 or degree-4 polynomial `p` using exact rational LDL^T.

    Returns `(denom, squares, const_rem)` where `squares = [(w_i, L_i_poly), ...]`,
    or None if `p` is not certified SOS + nonnegative constant.
    """
    if not p:
        return 1, [], 0
    deg = poly.degree(p)
    vs = poly.variables(p)
    if len(vs) > MAX_SOS_VARS:
        return None
    if deg == 0:
        c = p[()]
        return (1, [], c) if c >= 0 else None

    # Tarjan (1972) variable-block decomposition: if `p = c0 + p_1(B_1) + ... + p_r(B_r)`
    # separates into variable-disjoint even-degree blocks (no linear terms), factor each
    # Gram block independently in O(sum |B_k|^3) instead of O((sum |B_k|)^3)!
    if deg in (2, 4) and len(vs) >= 2 and all(poly.mono_degree(m) != 1 for m in p):
        parent = {v: v for v in vs}
        def _find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u
        for m in p:
            mvs = [v for v, _ in m]
            if len(mvs) >= 2:
                r0 = _find(mvs[0])
                for u in mvs[1:]:
                    parent[_find(u)] = r0
        groups = {}
        for v in vs:
            groups.setdefault(_find(v), []).append(v)
        if len(groups) >= 2:
            c0 = p.get((), 0)
            if c0 >= 0:
                v2g = {v: r for r, grp in groups.items() for v in grp}
                blocks = {r: {} for r in groups}
                for m, c in p.items():
                    if m:
                        blocks[v2g[m[0][0]]][m] = c
                decs = []
                ok_blocks = True
                for bp in blocks.values():
                    d_blk = sos_decompose_poly(bp)
                    if d_blk is None:
                        ok_blocks = False
                        break
                    decs.append(d_blk)
                if ok_blocks:
                    denom = 1
                    for d_b, _, _ in decs:
                        denom = lcm(denom, d_b)
                    squares = []
                    const_rem = c0 * denom
                    for d_b, sq_b, rem_b in decs:
                        scale = denom // d_b
                        const_rem += rem_b * scale
                        for w, L in sq_b:
                            squares.append((w * scale, L))
                    g_all = gcd(denom, const_rem, *(w for w, _ in squares)) if squares else gcd(denom, const_rem)
                    if g_all > 1:
                        denom //= g_all
                        const_rem //= g_all
                        squares = [(w // g_all, L) for w, L in squares]
                    return denom, squares, const_rem

    if deg == 2:
        # Basis: [x_0, ..., x_{n-1}, 1] so the constant residual sits cleanly at the end!
        basis = [((v, 1),) for v in vs] + [()]
        idx = {m: i for i, m in enumerate(basis)}
        N = len(basis)
        Q = [[Fraction(0)] * N for _ in range(N)]
        for m, c in p.items():
            d = poly.mono_degree(m)
            if d == 0:
                Q[N - 1][N - 1] += Fraction(c)
            elif d == 1:
                i = idx[m]
                Q[i][N - 1] += Fraction(c, 2)
                Q[N - 1][i] += Fraction(c, 2)
            elif d == 2:
                if len(m) == 1:
                    i = idx[((m[0][0], 1),)]
                    Q[i][i] += Fraction(c)
                else:
                    i = idx[((m[0][0], 1),)]
                    j = idx[((m[1][0], 1),)]
                    Q[i][j] += Fraction(c, 2)
                    Q[j][i] += Fraction(c, 2)
        res = _sos_from_gram(Q, basis)
        if res is None:
            return None
        denom, squares = res
        # Separate pure constant squares (L = c0) into `const_rem`.
        nonconst = []
        const_rem = 0
        for w, L in squares:
            if len(L) == 1 and () in L:
                const_rem += w * (L[()] ** 2)
            else:
                nonconst.append((w, L))
        # Exact verification!
        check = poly.const(const_rem)
        for w, L in nonconst:
            check = poly.add(check, poly.scale(poly.mul(L, L), w))
        if check != poly.scale(p, denom):
            return None
        return denom, nonconst, const_rem

    if deg == 4 and len(vs) <= 6:
        # Basis: all degree-2 monomials, degree-1 monomials, and constant `()`.
        deg2 = []
        for i, vi in enumerate(vs):
            deg2.append(((vi, 2),))
            for vj in vs[i + 1:]:
                deg2.append(((vi, 1), (vj, 1)))
        basis = deg2 + [((v, 1),) for v in vs] + [()]
        N = len(basis)
        # Map every product `basis[i] * basis[j]` to pairs `(i, j)`.
        prod_pairs = {}
        for i in range(N):
            for j in range(i, N):
                m = poly._mul_mono(basis[i], basis[j])
                prod_pairs.setdefault(m, []).append((i, j))
        # Build canonical symmetric Gram matrix (sign-aware avoids negative diagonals on mixed quartics).
        for mode in ('sign_aware', 'diag_first', 'even'):
            Q = [[Fraction(0)] * N for _ in range(N)]
            ok = True
            for m, c in p.items():
                pairs = prod_pairs.get(m)
                if not pairs:
                    ok = False
                    break
                if mode == 'sign_aware':
                    diag = [ij for ij in pairs if ij[0] == ij[1]]
                    off = [ij for ij in pairs if ij[0] != ij[1]]
                    if c > 0 and diag:
                        chosen = diag
                    elif c < 0 and off:
                        chosen = off
                    else:
                        chosen = pairs
                elif mode == 'diag_first':
                    diag = [ij for ij in pairs if ij[0] == ij[1]]
                    chosen = diag if diag else pairs
                else:
                    chosen = pairs
                share = Fraction(c, len(chosen))
                for i, j in chosen:
                    if i == j:
                        Q[i][i] += share
                    else:
                        Q[i][j] += share / 2
                        Q[j][i] += share / 2
            if not ok:
                continue
            res = _sos_from_gram(Q, basis)
            if res is None:
                continue
            denom, squares = res
            nonconst = []
            const_rem = 0
            for w, L in squares:
                if len(L) == 1 and () in L:
                    const_rem += w * (L[()] ** 2)
                else:
                    nonconst.append((w, L))
            check = poly.const(const_rem)
            for w, L in nonconst:
                check = poly.add(check, poly.scale(poly.mul(L, L), w))
            if check == poly.scale(p, denom):
                return denom, nonconst, const_rem
    return None


def _extract_quadratic_linear_part(p):
    """If the degree-2 homogeneous part of `p` is PSD, decompose `denom * p = sum w_i*L_i^2 + lin(x)`.

    Returns `(denom, squares, lin_poly)` or None.
    """
    if poly.degree(p) != 2:
        return None
    vs = poly.variables(p)
    if len(vs) > MAX_SOS_VARS:
        return None
    quad = {m: c for m, c in p.items() if poly.mono_degree(m) == 2}
    lin = {m: c for m, c in p.items() if poly.mono_degree(m) <= 1}
    if not quad:
        return None
    # Try full SOS first (completing the square); if that fails because of an unbounded linear term,
    # decompose just the homogeneous quadratic part.
    basis = [((v, 1),) for v in vs]
    idx = {m: i for i, m in enumerate(basis)}
    N = len(basis)
    Q = [[Fraction(0)] * N for _ in range(N)]
    for m, c in quad.items():
        if len(m) == 1:
            i = idx[((m[0][0], 1),)]
            Q[i][i] += Fraction(c)
        else:
            i = idx[((m[0][0], 1),)]
            j = idx[((m[1][0], 1),)]
            Q[i][j] += Fraction(c, 2)
            Q[j][i] += Fraction(c, 2)
    res = _sos_from_gram(Q, basis)
    if res is None:
        return None
    denom, squares = res
    lin_scaled = poly.scale(lin, denom)
    check = lin_scaled
    for w, L in squares:
        check = poly.add(check, poly.scale(poly.mul(L, L), w))
    if check != poly.scale(p, denom):
        return None
    return denom, squares, lin_scaled


def sos_bounds(eqs, ineqs):
    """Extract certified exact integer bounding boxes `-B <= x_v <= B` via `AlgebraicCert.sos_bound`.

    Looks for equations `e(x) = 0` or inequalities `g(x) >= 0` that can be written as
    `M - (u^2 + S)` with `S` SOS and `M >= 0`, yielding `|x_v| <= isqrt(M // w_v)`.
    Returns dict `{var_id: dict(bound=B, source_kind=..., source_idx=..., sign=..., denom=..., M=..., squares=...)}`.
    """
    bounds = {}
    candidates = []
    for i, e in enumerate(eqs):
        if poly.degree(e) in (2, 4):
            candidates.append(('eq', i, 1, e))
            candidates.append(('eq', i, -1, poly.neg(e)))
    for j, g in enumerate(ineqs):
        if poly.degree(g) in (2, 4):
            # `g >= 0` means `-g <= 0`, i.e., `(-g + c0) <= c0`.
            candidates.append(('ineq', j, -1, poly.neg(g)))

    for kind, idx, sgn, p in candidates:
        if poly.degree(p) != 2:
            continue
        c0 = p.get((), 0)
        if c0 >= 0:
            continue
        vs = poly.variables(p)
        for v in vs:
            # Put `v` last among variables (`basis = [other, v, ()]`) so a single Schur
            # elimination yields both `d_v` (maximal `v^2` weight) and `rem_const`!
            other = [u for u in vs if u != v]
            basis = [((u, 1),) for u in other] + [((v, 1),), ()]
            bidx = {m: k for k, m in enumerate(basis)}
            N = len(basis)
            Q = [[Fraction(0)] * N for _ in range(N)]
            for m, c in p.items():
                d = poly.mono_degree(m)
                if d == 0:
                    Q[N - 1][N - 1] += Fraction(c)
                elif d == 1:
                    k = bidx[m]
                    Q[k][N - 1] += Fraction(c, 2)
                    Q[N - 1][k] += Fraction(c, 2)
                elif d == 2:
                    if len(m) == 1:
                        k = bidx[((m[0][0], 1),)]
                        Q[k][k] += Fraction(c)
                    else:
                        k1 = bidx[((m[0][0], 1),)]
                        k2 = bidx[((m[1][0], 1),)]
                        Q[k1][k2] += Fraction(c, 2)
                        Q[k2][k1] += Fraction(c, 2)
            # Single Schur complement over `0 .. N-2` to read `d_v`, `shift_v`, and `rem_const`.
            A = [[Q[r][c] for c in range(N)] for r in range(N)]
            ok_elim = True
            for k in range(N - 1):
                d = A[k][k]
                if d < 0 or (d == 0 and any(A[k][j] != 0 for j in range(k + 1, N))):
                    ok_elim = False
                    break
                if d == 0:
                    continue
                for i in range(k + 1, N):
                    if A[k][i]:
                        f = A[k][i] / d
                        for j in range(i, N):
                            A[i][j] -= f * A[k][j]
                            A[j][i] = A[i][j]
            if not ok_elim:
                continue
            d_v = A[N - 2][N - 2]
            rem_const = A[N - 1][N - 1]
            if d_v <= 0 or rem_const > 0:
                continue
            shift_v = A[N - 2][N - 1] / d_v
            if shift_v == 0:
                w_try = d_v
                M_frac = -rem_const
                Q[N - 2][N - 2] -= w_try
                Q[N - 1][N - 1] += M_frac
                res4 = _sos_from_gram(Q, basis)
            else:
                w_try = d_v / 2
                Q[N - 2][N - 2] -= w_try
                A4 = [[Q[r][c] for c in range(N)] for r in range(N)]
                ok4 = True
                for k in range(N - 1):
                    d = A4[k][k]
                    if d < 0 or (d == 0 and any(A4[k][j] != 0 for j in range(k + 1, N))):
                        ok4 = False
                        break
                    if d == 0:
                        continue
                    for i in range(k + 1, N):
                        if A4[k][i]:
                            f = A4[k][i] / d
                            for j in range(i, N):
                                A4[i][j] -= f * A4[k][j]
                                A4[j][i] = A4[i][j]
                if not ok4:
                    continue
                M_frac = -A4[N - 1][N - 1]
                if M_frac < 0:
                    continue
                Q[N - 1][N - 1] += M_frac
                res4 = _sos_from_gram(Q, basis)
            if res4 is None:
                continue
            den4, sq4 = res4
            p_w, q_w = w_try.numerator, w_try.denominator
            K0 = lcm(lcm(den4, q_w), M_frac.denominator)
            val0 = K0 * p_w // q_w
            sf, rem_v, f = 1, val0, 2
            while f * f <= rem_v:
                while rem_v % (f * f) == 0:
                    rem_v //= f * f
                if rem_v % f == 0:
                    sf *= f
                    rem_v //= f
                f += 1
            sf *= rem_v
            K = K0 * sf
            a_sq = K * p_w // q_w
            a = isqrt(a_sq)
            if a * a != a_sq:
                continue
            M_int = int(K * M_frac)
            sq_scaled = [(w * (K // den4), L) for w, L in sq4]
            lhs = poly.add(poly.scale(p, K), poly.const(M_int))
            rhs = poly.scale({((v, 2),): 1}, a * a)
            for w, L in sq_scaled:
                rhs = poly.add(rhs, poly.scale(poly.mul(L, L), w))
            if lhs != rhs:
                continue
            B_av = isqrt(M_int)
            B_v = B_av // a
            if v not in bounds or B_v < bounds[v]['bound']:
                bounds[v] = dict(
                    var=v, bound=B_v, a=a, B_av=B_av, M=M_int, K=K,
                    source_kind=kind, source_idx=idx, sign=sgn,
                    squares=sq_scaled,
                )
    return bounds


def prove_sos(vars_list, eqs, ineqs):
    """Prove unsatisfiability using exact LDL^T SOS and Positivstellensatz + Farkas bridge.

    Handles:
      1. Pure SOS refutation on a single equation `±e = 0` or inequality `-g <= 0`
         (`denom * (±e) = sum w_i L_i^2 + C` with `C > 0`).
      2. Nonlinear-to-linear SOS bridge: for any degree-2 equation `e = 0` or inequality `g >= 0`
         whose homogeneous quadratic part is PSD (`denom * P = sum w_i L_i^2 + lin(x)`),
         derive the certified linear inequality `-lin(x) >= 0` and pass the augmented linear
         system to `prove_ilp` (Farkas + CG + B&B)!
    """
    # 1. Direct single-constraint SOS refutation (degree 2 or 4).
    for i, e in enumerate(eqs):
        if poly.degree(e) not in (2, 4):
            continue
        for sgn in (1, -1):
            p = e if sgn == 1 else poly.neg(e)
            dec = sos_decompose_poly(p)
            if dec is not None:
                denom, squares, const_rem = dec
                if const_rem > 0:
                    return dict(kind='sos_direct', source_kind='eq', source_idx=i,
                                sign=sgn, denom=denom, squares=squares, const=const_rem)
    for j, g in enumerate(ineqs):
        if poly.degree(g) not in (2, 4):
            continue
        dec = sos_decompose_poly(poly.neg(g))
        if dec is not None:
            denom, squares, const_rem = dec
            if const_rem > 0:
                return dict(kind='sos_direct', source_kind='ineq', source_idx=j,
                            sign=-1, denom=denom, squares=squares, const=const_rem)

    # 2. SOS-to-Farkas Positivstellensatz bridge (extract linear consequences of PSD quadratics).
    derived_lin = []
    for i, e in enumerate(eqs):
        if poly.degree(e) != 2:
            continue
        for sgn in (1, -1):
            p = e if sgn == 1 else poly.neg(e)
            ext = _extract_quadratic_linear_part(p)
            if ext is not None:
                denom, squares, lin_poly = ext
                # `denom * (sgn * e) = sum w_i L_i^2 + lin_poly = 0` => `-lin_poly >= 0`!
                derived_lin.append(dict(source_kind='eq', source_idx=i, sign=sgn,
                                        denom=denom, squares=squares, ineq=poly.neg(lin_poly)))
    for j, g in enumerate(ineqs):
        if poly.degree(g) != 2:
            continue
        ext = _extract_quadratic_linear_part(poly.neg(g))
        if ext is not None:
            denom, squares, lin_poly = ext
            # `denom * (-g) = sum w_i L_i^2 + lin_poly <= 0` => `-lin_poly >= 0`!
            derived_lin.append(dict(source_kind='ineq', source_idx=j, sign=-1,
                                    denom=denom, squares=squares, ineq=poly.neg(lin_poly)))

    if derived_lin:
        base_n = len(ineqs)
        aug_ineqs = list(ineqs) + [d['ineq'] for d in derived_lin]
        ilp = prove_ilp(vars_list, eqs, aug_ineqs)
        if ilp is not None:
            # Prune any derived SOS inequalities that the ILP proof didn't actually use!
            used_der = sorted({idx - base_n for idx in ilp['ineq_indices'] if idx >= base_n})
            der_remap = {old_d: new_d for new_d, old_d in enumerate(used_der)}
            pruned_der = [derived_lin[old_d] for old_d in used_der]
            new_ineq_indices = [
                idx if idx < base_n else base_n + der_remap[idx - base_n]
                for idx in ilp['ineq_indices']
            ]
            ilp = dict(ilp, ineq_indices=new_ineq_indices)
            return dict(kind='sos_ilp', derived=pruned_der, base_ineq_count=base_n, ilp=ilp)
    return None


# ---------------------------------------------------------------------------
# Record interface (`discover`) and Lean proof emission (`emit`)
# ---------------------------------------------------------------------------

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


def discover(record):
    """Try Farkas/CG/B&B ILP, SOS/Positivstellensatz, and Buchberger Nullstellensatz on a record."""
    vars_list, eqs, ineqs = parse_record(record)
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
