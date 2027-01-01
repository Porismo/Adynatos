"""Exact rational simplex, Chvatal-Gomory cutting planes, and ILP branch-and-bound.

Extracted from `algebraic_cert.py`; every refutation is self-verified over exact integers
and backward-pruned to drop dead cuts and unused hypotheses.
"""
from fractions import Fraction
from math import floor, gcd, lcm

import poly

MAX_SIMPLEX_ITERS = 600
MAX_CG_ROUNDS = 6
MAX_BB_NODES = 48
MAX_BB_DEPTH = 8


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

    # Quick check for constant contradiction (run through `_finalize_ilp` to drop decoy hyps).
    for idx, e in zip(eq_indices, eq_polys):
        if poly.degree(e) == 0 and e:
            c = e[()]
            return _finalize_ilp(eq_indices, ineq_indices,
                                 dict(kind='const_eq', eq_pos=eq_indices.index(idx), c=c))
    for idx, g in zip(ineq_indices, ineq_polys):
        if poly.degree(g) == 0 and g.get((), 0) < 0:
            im = [0] * len(ineq_polys)
            im[ineq_indices.index(idx)] = 1
            return _finalize_ilp(eq_indices, ineq_indices,
                                 dict(kind='farkas', eq_mults=[0] * len(eq_polys),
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
