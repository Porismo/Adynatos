"""Full-context AND/OR solver over arbitrary-variable/degree sparse integer polynomials.

Combines Tarjan connected-component decomposition, Goto canonical state memoization,
Haralick-Elliott witness screening, OR-transforms (elimination, translation, unimodular
shear), and AND-splits (disjunction, zero-product, constant-product divisor, interval,
sign trichotomy, residue) with every leaf closer.
"""
from itertools import product

import algebraic_cert
import lrat
import poly as sp

ANDOR_DEPTH = 3
ANDOR_NODES = 48
MAX_DIVISOR_CONST = 48
MAX_INTERVAL_SPLIT = 9


def _collect_andor_leaves(node, out):
    kind = node.get('kind')
    if kind == 'registry_leaf':
        out.append(node['seed'])
    elif kind == 'algebraic_leaf':
        out.append(dict(method='algebraic_cert', plan=node['plan']))
    elif kind == 'lrat_leaf':
        out.append(dict(method='lrat', plan=node['plan']))
    elif kind == 'mod_eq':
        out.append(dict(method='mod_eq'))
    elif kind in ('eliminate', 'translate', 'shear'):
        _collect_andor_leaves(node['child'], out)
    elif kind in ('split_disj', 'split_product', 'split_divisor', 'split_sign',
                  'split_interval', 'split_residue'):
        for ch in node['children']:
            _collect_andor_leaves(ch['child'], out)


def _parse_ctx(record):
    """Build a full-context state dict from a `Probe.lean` record."""
    eqs = []
    for t in record.get('polynomials', ()):
        try:
            eqs.append(sp.from_tree(t))
        except ValueError:
            continue
    ineqs = []
    for item in record.get('inequalities', ()):
        try:
            p = sp.from_tree(item['poly'])
        except ValueError:
            continue
        if item.get('strict'):
            p = sp.sub(p, sp.const(1))
        ineqs.append(p)
    diseqs = []
    for item in record.get('disequalities', ()):
        try:
            diseqs.append(sp.from_tree(item['poly']))
        except ValueError:
            continue
    disjs = []
    for item in record.get('disjunctions', ()):
        vals = sorted(set(item['values']))
        disjs.append(dict(var=item['var'], values=vals))
    vars_list = sorted({
        *(v for p in eqs + ineqs + diseqs for v in sp.variables(p)),
        *(d['var'] for d in disjs),
    })
    return dict(vars=vars_list, eqs=eqs, ineqs=ineqs, diseqs=diseqs, disjs=disjs)


def _sub_ctx(ctx, subs, drop_vars=(), drop_eq_idx=None, extra_eqs=(), extra_ineqs=(),
             drop_disj_idx=None):
    """Apply variable substitution `subs` and return a fresh normalized context."""
    eqs = []
    eq_src = []
    for i, e in enumerate(ctx['eqs']):
        if i == drop_eq_idx:
            continue
        ne = sp.substitute(e, subs) if subs else dict(e)
        if ne:
            eqs.append(ne)
            eq_src.append(i)
    for e in extra_eqs:
        if e:
            eqs.append(e)
            eq_src.append(-1)

    ineqs = []
    ineq_src = []
    for j, g in enumerate(ctx['ineqs']):
        ng = sp.substitute(g, subs) if subs else dict(g)
        ineqs.append(ng)
        ineq_src.append(j)
    for g in extra_ineqs:
        ineqs.append(g)
        ineq_src.append(-1)

    diseqs = []
    diseq_src = []
    for k, d in enumerate(ctx['diseqs']):
        nd = sp.substitute(d, subs) if subs else dict(d)
        diseqs.append(nd)
        diseq_src.append(k)

    disjs = []
    for idx, dj in enumerate(ctx['disjs']):
        if idx == drop_disj_idx or dj['var'] in drop_vars or dj['var'] in subs:
            continue
        disjs.append(dj)

    drop_set = set(drop_vars)
    used_vars = sorted({
        *(v for v in ctx['vars'] if v not in drop_set),
        *(v for p in eqs + ineqs + diseqs for v in sp.variables(p)),
        *(d['var'] for d in disjs),
    })
    return dict(vars=used_vars, eqs=eqs, ineqs=ineqs, diseqs=diseqs, disjs=disjs,
                eq_src=eq_src, ineq_src=ineq_src, diseq_src=diseq_src)


def _try_leaf(ctx, methods, depth, *, allow_direct=True, checked_dioph=None):
    """Try every leaf closer on `ctx`. Returns a leaf proof node or None."""
    # 1. Constant contradictions.
    for i, e in enumerate(ctx['eqs']):
        if sp.degree(e) == 0 and e:
            return dict(kind='const_eq', idx=i, val=e[()])
    for j, g in enumerate(ctx['ineqs']):
        if sp.degree(g) == 0 and g.get((), 0) < 0:
            return dict(kind='const_ineq', idx=j, val=g[()])
    for k, d in enumerate(ctx['diseqs']):
        if not d:
            return dict(kind='const_diseq', idx=k)
    for idx, dj in enumerate(ctx['disjs']):
        if not dj['values']:
            return dict(kind='const_disj', idx=idx)

    # 2. Small-modulus obstruction on any single equation with <= 3 variables.
    for i, e in enumerate(ctx['eqs']):
        vs = sp.variables(e)
        if not 1 <= len(vs) <= 3:
            continue
        for mod in (2, 3, 4, 5, 7, 8, 9):
            if mod ** len(vs) > 729:
                continue
            has_sol = False
            for tup in product(range(mod), repeat=len(vs)):
                if sp.eval_mod(e, dict(zip(vs, tup)), mod) == 0:
                    has_sol = True
                    break
            if not has_sol:
                return dict(kind='mod_eq', idx=i, mod=mod, vars=vs, poly=e)

    # 3. Algebraic certificate engine (Farkas/CG/B&B ILP, SOS/Positivstellensatz, Nullstellensatz).
    if allow_direct or depth > 0:
        plan = algebraic_cert.prove_ilp(ctx['vars'], ctx['eqs'], ctx['ineqs'])
        if plan is None:
            plan = algebraic_cert.prove_sos(ctx['vars'], ctx['eqs'], ctx['ineqs'])
        if plan is None:
            plan = algebraic_cert.prove_nullstellensatz(ctx['eqs'])
        if plan is not None:
            return dict(kind='algebraic_leaf', plan=dict(plan, vars_list=list(ctx['vars']),
                                                         eqs=list(ctx['eqs']), ineqs=list(ctx['ineqs'])))

        # 4. Bounded-integer LRAT SAT refutation.
        lp = lrat.discover_bounded(ctx['vars'], ctx['eqs'], ctx['ineqs'], ctx['diseqs'], ctx['disjs'])
        if lp is not None:
            return dict(kind='lrat_leaf', plan=lp)

    # 5. Unconditional single-equation Diophantine refuters on transformed/split equations!
    #    Skip equations whose canonical form was already tested in this search (`checked_dioph`).
    if methods and depth > 0:
        unconditional = {
            'exhaustive', 'forced', 'square_tail', 'quadratic_divisor', 'norm_factor',
            'power_cover', 'cubic', 'split_norm', 'reciprocity', 'conic', 'divisor_cover',
            'coupled',
        }
        for i, e in enumerate(ctx['eqs']):
            vs = sp.variables(e)
            if not vs or len(vs) > 5 or sp.degree(e) > 8:
                continue
            ekey = sp.canonical(e)
            if checked_dioph is not None:
                if ekey in checked_dioph:
                    continue
                checked_dioph.add(ekey)
            if sp.has_small_witness(vs, [e]):
                continue
            mini_rec = dict(id='', polynomials=[sp.to_tree(e)], divides=[],
                            inequalities=[], disequalities=[], disjunctions=[])
            for m in methods:
                if m.name not in unconditional:
                    continue
                seed = m.find(mini_rec)
                if seed is not None:
                    return dict(kind='registry_leaf', eq_idx=i, eq_poly=e, seed=seed)
    return None


def _find_elimination(ctx):
    """Find an equation `e_i = s * v + R(other) = 0` (`s ∈ {1, -1}`) where `v` occurs linearly alone."""
    for i, e in enumerate(ctx['eqs']):
        if len(e) < 2:
            continue
        for v in sp.variables(e):
            # Check `v` appears ONLY in the single linear monomial `((v, 1),)` with coeff ±1.
            v_terms = [(m, c) for m, c in e.items() if any(u == v for u, _ in m)]
            if len(v_terms) == 1 and v_terms[0][0] == ((v, 1),) and abs(v_terms[0][1]) == 1:
                s = v_terms[0][1]
                rest = {m: c for m, c in e.items() if m != ((v, 1),)}
                # `s * v + rest = 0` => `v = (-s) * rest`.
                expr = sp.scale(rest, -s)
                if sp.degree(expr) <= 3 and len(expr) <= 6:
                    # Only eliminate if `v` appears in at least one other constraint!
                    others = [p for idx, p in enumerate(ctx['eqs']) if idx != i] + ctx['ineqs'] + ctx['diseqs']
                    if any(v in sp.variables(p) for p in others):
                        return i, v, s, expr
    return None


def _find_translation(ctx):
    """Find a shift `u = v + c` that eliminates the `(d-1)`-th term of `a*v^d + b*v^(d-1) + ...`."""
    for i, e in enumerate(ctx['eqs']):
        for v in sp.variables(e):
            d = sp.var_degree(e, v)
            if d < 2 or d > 4:
                continue
            top = [(m, c) for m, c in e.items() if dict(m).get(v, 0) == d]
            if len(top) != 1 or top[0][0] != ((v, d),):
                continue
            a = top[0][1]
            sub = [(m, c) for m, c in e.items() if dict(m).get(v, 0) == d - 1]
            if len(sub) != 1 or sub[0][0] != ((v, d - 1),):
                continue
            b = sub[0][1]
            if b != 0 and b % (d * a) == 0:
                shift = b // (d * a)
                if 1 <= abs(shift) <= 32:
                    return v, shift
    return None


def _find_shear(ctx):
    """Find a unimodular shear `u = x + k*y` (`k ∈ {-2,-1,1,2}`) strictly reducing term count."""
    for e in ctx['eqs']:
        vs = sp.variables(e)
        if len(vs) != 2 or sp.degree(e) < 2 or sp.degree(e) > 4:
            continue
        x, y = vs
        # Require at least one mixed monomial `x^a * y^b` (`a, b >= 1`).
        if not any(len(m) == 2 for m in e):
            continue
        best = None
        for vx, vy in ((x, y), (y, x)):
            for k in (-2, -1, 1, 2):
                # `u = vx + k*vy` => `vx = u - k*vy`.
                try:
                    img = sp.substitute(e, {vx: sp.add(sp.var(vx), sp.scale(sp.var(vy), -k))})
                except ValueError:
                    continue
                if len(img) < len(e) and (best is None or len(img) < best[0]):
                    best = (len(img), vx, vy, k)
        if best is not None:
            return best[1], best[2], best[3]
    return None


def _find_product_zero(ctx):
    """Detect a factorable equation `e_i = F1 * F2 = 0` (monomial factor or difference of squares)."""
    for i, e in enumerate(ctx['eqs']):
        if sp.degree(e) < 2 or not e:
            continue
        # 1. Common variable factor `v` dividing every term of `e`: `e = v * Q`.
        common = set(sp.variables(e))
        for m in e:
            common &= {u for u, _ in m}
        if common:
            v = min(common)
            Q = {}
            for m, c in e.items():
                dm = dict(m)
                dm[v] -= 1
                if dm[v] == 0:
                    del dm[v]
                Q[tuple(sorted(dm.items()))] = c
            return i, sp.var(v), Q
        # 2. Univariate integer root `r` in `[-16, 16]`: `e = (v - r) * Q`.
        vs = sp.variables(e)
        if len(vs) == 1:
            v = vs[0]
            deg = sp.degree(e)
            coeffs = [e.get(((v, k),) if k else (), 0) for k in range(deg + 1)]
            for r in range(-16, 17):
                if sum(c * (r ** k) for k, c in enumerate(coeffs)) == 0:
                    # Synthetic division by `(v - r)`.
                    q_coeffs = [0] * deg
                    rem = 0
                    for k in range(deg, 0, -1):
                        cur = coeffs[k] + rem
                        q_coeffs[k - 1] = cur
                        rem = cur * r
                    if coeffs[0] + rem == 0:
                        F1 = sp.sub(sp.var(v), sp.const(r))
                        F2 = {(((v, k),) if k else ()): c for k, c in enumerate(q_coeffs) if c}
                        if sp.mul(F1, F2) == e:
                            return i, F1, F2
        # 3. Linear factor `(v - r)` in multivariate polynomial: test if `e(v = r) == 0` identically!
        if len(vs) <= 4 and len(e) <= 16:
            for v in vs:
                for r in range(-8, 9):
                    if not sp.substitute(e, {v: sp.const(r)}):
                        # Divide `e` by `(v - r)` treating other vars as coefficients!
                        F1 = sp.sub(sp.var(v), sp.const(r))
                        d_v = sp.var_degree(e, v)
                        # Group terms by power of `v`.
                        buckets = [{} for _ in range(d_v + 1)]
                        for m, c in e.items():
                            dm = dict(m)
                            ev = dm.pop(v, 0)
                            buckets[ev][tuple(sorted(dm.items()))] = c
                        q_buckets = [{} for _ in range(d_v)]
                        rem = {}
                        for k in range(d_v, 0, -1):
                            cur = sp.add(buckets[k], rem)
                            q_buckets[k - 1] = cur
                            rem = sp.scale(cur, r)
                        if not sp.add(buckets[0], rem):
                            F2 = {}
                            for k, b in enumerate(q_buckets):
                                for m_rest, c in b.items():
                                    m_full = tuple(sorted(list(m_rest) + ([(v, k)] if k else [])))
                                    F2[m_full] = c
                            if sp.mul(F1, F2) == e:
                                return i, F1, F2
    return None


def _find_divisor_const(ctx):
    """Detect `L1 * L2 = C` (`0 < |C| <= MAX_DIVISOR_CONST`) for linear `L1, L2` (e.g. `x * y = 6`)."""
    for i, e in enumerate(ctx['eqs']):
        if sp.degree(e) != 2:
            continue
        c0 = e.get((), 0)
        if c0 == 0 or abs(c0) > MAX_DIVISOR_CONST:
            continue
        # Simple bilinear form `a*x*y + b*x + d*y + c0 = 0` with `a = ±1`!
        # `(a*x + d) * (y + b/a) = d*b/a - c0` (when `a = ±1`, `b/a = a*b` is integral!).
        vs = sp.variables(e)
        if len(vs) != 2:
            continue
        x, y = vs
        if ((x, 2),) in e or ((y, 2),) in e:
            continue
        a = e.get(((x, 1), (y, 1)), 0)
        if abs(a) != 1:
            continue
        bx = e.get(((x, 1),), 0)
        dy = e.get(((y, 1),), 0)
        # `a * (x + a*dy) * (y + a*bx) = a*dy*bx - c0` -> check:
        # `(a*x + dy) * (y + a*bx) = a*x*y + a^2*bx*x + dy*y + a*dy*bx = a*x*y + bx*x + dy*y + a*dy*bx`!
        # So `(a*x + dy) * (y + a*bx) = a*dy*bx - c0`!
        L1 = sp.add(sp.scale(sp.var(x), a), sp.const(dy))
        L2 = sp.add(sp.var(y), sp.const(a * bx))
        C = a * dy * bx - c0
        if C != 0 and abs(C) <= MAX_DIVISOR_CONST and sp.sub(sp.mul(L1, L2), sp.const(C)) == e:
            divs = [d for d in range(1, abs(C) + 1) if abs(C) % d == 0]
            all_divs = [-d for d in reversed(divs)] + divs
            return i, L1, L2, C, all_divs
    return None


def _find_interval_split(ctx):
    """Find a variable with a small integer range `lo <= v <= hi` (from linear bounds or SOS)."""
    domains = lrat._extract_domains(ctx['vars'], ctx['eqs'], ctx['ineqs'], ctx['disjs'])
    best = None
    for v, dom in domains.items():
        if dom['kind'] == 'disj':
            continue  # handled by `split_disj` directly
        if 2 <= len(dom['vals']) <= MAX_INTERVAL_SPLIT:
            if best is None or len(dom['vals']) < len(best[1]['vals']):
                best = (v, dom)
    return best


def _ctx_canonical_key(ctx):
    """Goto (1974) canonical state key for visited-DAG deduplication."""
    eqs_k = tuple(sorted(sp.canonical(e) for e in ctx['eqs']))
    ineqs_k = tuple(sorted(tuple(sorted(sp.primitive(g)[0].items())) for g in ctx['ineqs']))
    diseqs_k = tuple(sorted(sp.canonical(d) for d in ctx['diseqs']))
    disjs_k = tuple(sorted((dj['var'], tuple(dj['values'])) for dj in ctx['disjs']))
    return (eqs_k, ineqs_k, diseqs_k, disjs_k)


def _var_priority(ctx, v):
    """Bertele-Brioschi (1972) / Haralick-Elliott (1980) fail-first variable score:
    prefer variables appearing in the most constraints with lowest max degree."""
    count = 0
    max_deg = 0
    for p in ctx['eqs'] + ctx['ineqs'] + ctx['diseqs']:
        d = sp.var_degree(p, v)
        if d > 0:
            count += 1
            if d > max_deg:
                max_deg = d
    return (-count, max_deg, v)


def _solve_component(comp_ctx, methods, max_depth, max_nodes, allow_direct):
    budget = [max_nodes]
    next_var = [max(comp_ctx['vars'], default=-1) + 1]
    failed_depth = {}   # canonical state key -> smallest depth already known to fail
    checked_dioph = {sp.canonical(e) for e in comp_ctx['eqs']}

    def dfs(ctx, depth, did_transform):
        if budget[0] <= 0:
            return None
        # P3 Haralick-Elliott witness screen: prune any satisfiable node in < 0.1 ms!
        if sp.has_small_witness(ctx['vars'], ctx['eqs'], ctx['ineqs'], ctx['diseqs'], ctx['disjs']) is not None:
            return None
        ckey = _ctx_canonical_key(ctx)
        prev = failed_depth.get(ckey)
        if prev is not None and prev <= depth:
            return None
        budget[0] -= 1

        leaf = _try_leaf(ctx, methods, depth, allow_direct=(allow_direct or did_transform),
                         checked_dioph=checked_dioph)
        if leaf is not None:
            return leaf
        if depth >= max_depth:
            failed_depth[ckey] = depth
            return None

        # --- OR-transforms (deterministic single-branch reductions) ---
        elim = _find_elimination(ctx)
        if elim is not None:
            eq_idx, v, sgn, expr = elim
            child_ctx = _sub_ctx(ctx, {v: expr}, drop_vars=(v,), drop_eq_idx=eq_idx)
            ch = dfs(child_ctx, depth + 1, True)
            if ch is not None:
                return dict(kind='eliminate', eq_idx=eq_idx, var=v, sign=sgn, expr=expr,
                            child_ctx=child_ctx, child=ch)

        tr = _find_translation(ctx)
        if tr is not None:
            v, shift = tr
            u = next_var[0]
            next_var[0] += 1
            sub_map = {v: sp.sub(sp.var(u), sp.const(shift))}
            child_ctx = _sub_ctx(ctx, sub_map, drop_vars=(v,))
            ch = dfs(child_ctx, depth + 1, True)
            if ch is not None:
                return dict(kind='translate', var=v, new_var=u, shift=shift,
                            child_ctx=child_ctx, child=ch)

        sh = _find_shear(ctx)
        if sh is not None:
            vx, vy, k = sh
            u = next_var[0]
            next_var[0] += 1
            sub_map = {vx: sp.add(sp.var(u), sp.scale(sp.var(vy), -k))}
            child_ctx = _sub_ctx(ctx, sub_map, drop_vars=(vx,))
            ch = dfs(child_ctx, depth + 1, True)
            if ch is not None:
                return dict(kind='shear', var=vx, other=vy, new_var=u, k=k,
                            child_ctx=child_ctx, child=ch)

        # --- AND-splits (all branches must close!) ---
        # 1. Explicit disjunction split (MRV: smallest domain first).
        if ctx['disjs']:
            d_idx = min(range(len(ctx['disjs'])), key=lambda k: len(ctx['disjs'][k]['values']))
            dj = ctx['disjs'][d_idx]
            if 1 <= len(dj['values']) <= 12:
                v = dj['var']
                children = []
                ok = True
                for val in dj['values']:
                    child_ctx = _sub_ctx(ctx, {v: sp.const(val)}, drop_vars=(v,), drop_disj_idx=d_idx)
                    ch = dfs(child_ctx, depth + 1, True)
                    if ch is None:
                        ok = False
                        break
                    children.append(dict(val=val, child_ctx=child_ctx, child=ch))
                if ok:
                    return dict(kind='split_disj', disj_idx=d_idx, var=v, values=dj['values'],
                                children=children)

        # 2. Factorable `F1 * F2 = 0` product split.
        prod0 = _find_product_zero(ctx)
        if prod0 is not None:
            eq_idx, F1, F2 = prod0
            children = []
            ok = True
            for fac in (F1, F2):
                child_ctx = _sub_ctx(ctx, {}, drop_eq_idx=eq_idx, extra_eqs=(fac,))
                ch = dfs(child_ctx, depth + 1, True)
                if ch is None:
                    ok = False
                    break
                children.append(dict(factor=fac, child_ctx=child_ctx, child=ch))
            if ok:
                return dict(kind='split_product', eq_idx=eq_idx, F1=F1, F2=F2, children=children)

        # 3. Divisor split on `L1 * L2 = C`.
        divc = _find_divisor_const(ctx)
        if divc is not None:
            eq_idx, L1, L2, C, divs = divc
            children = []
            ok = True
            for d in divs:
                e1 = sp.sub(L1, sp.const(d))
                e2 = sp.sub(L2, sp.const(C // d))
                child_ctx = _sub_ctx(ctx, {}, drop_eq_idx=eq_idx, extra_eqs=(e1, e2))
                ch = dfs(child_ctx, depth + 1, True)
                if ch is None:
                    ok = False
                    break
                children.append(dict(div=d, quot=C // d, child_ctx=child_ctx, child=ch))
            if ok:
                return dict(kind='split_divisor', eq_idx=eq_idx, L1=L1, L2=L2, C=C,
                            divs=divs, children=children)

        # 4. Tight interval split (from linear box or SOS bounding box).
        iv = _find_interval_split(ctx)
        if iv is not None:
            v, dom = iv
            children = []
            ok = True
            for val in dom['vals']:
                child_ctx = _sub_ctx(ctx, {v: sp.const(val)}, drop_vars=(v,))
                ch = dfs(child_ctx, depth + 1, True)
                if ch is None:
                    ok = False
                    break
                children.append(dict(val=val, child_ctx=child_ctx, child=ch))
            if ok:
                return dict(kind='split_interval', var=v, dom=dom, children=children)

        # 5. Sign split (`v = 0 | v >= 1 | v <= -1`) with fail-first variable ordering.
        if (ctx['ineqs'] or ctx['diseqs']) and ctx['vars'] and depth + 1 <= max_depth:
            def _sign_known(v):
                for g in ctx['ineqs']:
                    if sp.degree(g) == 1 and sp.variables(g) == [v]:
                        a = g.get(((v, 1),), 0)
                        c0 = g.get((), 0)
                        if (a > 0 and c0 <= -a) or (a < 0 and c0 <= a):
                            return True
                return False

            ordered_vs = sorted([u for u in ctx['vars'] if not _sign_known(u)],
                                key=lambda u: _var_priority(ctx, u))
            for v in ordered_vs[:2]:
                branches = [
                    ('zero', _sub_ctx(ctx, {v: sp.const(0)}, drop_vars=(v,))),
                    ('pos', _sub_ctx(ctx, {}, extra_ineqs=(sp.sub(sp.var(v), sp.const(1)),))),
                    ('neg', _sub_ctx(ctx, {}, extra_ineqs=(sp.sub(sp.neg(sp.var(v)), sp.const(1)),))),
                ]
                children = []
                ok = True
                for tag, bctx in branches:
                    ch = dfs(bctx, depth + 1, True)
                    if ch is None:
                        ok = False
                        break
                    children.append(dict(tag=tag, child_ctx=bctx, child=ch))
                if ok:
                    return dict(kind='split_sign', var=v, children=children)

        # 6. Residue split mod 2 (fail-first variable ordering + integer content division).
        if ctx['eqs'] and ctx['vars'] and depth + 1 <= max_depth:
            v = min(ctx['vars'], key=lambda u: _var_priority(ctx, u))
            q = next_var[0]
            next_var[0] += 1
            children = []
            ok = True
            for r in (0, 1):
                sub_map = {v: sp.add(sp.scale(sp.var(q), 2), sp.const(r))}
                raw_ctx = _sub_ctx(ctx, sub_map, drop_vars=(v,))
                divs_c = []
                red_eqs = []
                for e in raw_ctx['eqs']:
                    g = sp.content(e)
                    if g > 1:
                        red_eqs.append({m: c // g for m, c in e.items()})
                        divs_c.append(g)
                    else:
                        red_eqs.append(e)
                        divs_c.append(1)
                red_ctx = dict(raw_ctx, eqs=red_eqs)
                ch = dfs(red_ctx, depth + 1, True)
                if ch is None:
                    ok = False
                    break
                children.append(dict(rem=r, content_divs=divs_c, child_ctx=red_ctx, child=ch))
            if ok:
                return dict(kind='split_residue', var=v, new_var=q, mod=2, children=children)

        failed_depth[ckey] = depth
        return None

    return dfs(comp_ctx, 0, False)


def solve_context(record, methods=None, *, max_depth=ANDOR_DEPTH, max_nodes=ANDOR_NODES,
                  allow_direct=True):
    """Full-context AND/OR solver with Tarjan (1972) connected-component decomposition.

    Splits variable-disjoint constraint blocks first and solves the smallest component;
    if any component is unsatisfiable, emits ONLY that component's variables and hypotheses.
    """
    root_ctx = _parse_ctx(record)
    if not root_ctx['eqs'] and not root_ctx['ineqs'] and not root_ctx['diseqs'] and not root_ctx['disjs']:
        return None

    # P1 Tarjan connected-component decomposition: solve smallest independent block first!
    comps = sp.connected_components(
        root_ctx['vars'], root_ctx['eqs'], root_ctx['ineqs'], root_ctx['diseqs'], root_ctx['disjs']
    )
    if len(comps) >= 2:
        for cvars, ceq_i, cin_i, cdi_i, cdj_i in comps:
            comp_ctx = dict(
                vars=cvars,
                eqs=[root_ctx['eqs'][i] for i in ceq_i],
                ineqs=[root_ctx['ineqs'][j] for j in cin_i],
                diseqs=[root_ctx['diseqs'][k] for k in cdi_i],
                disjs=[root_ctx['disjs'][d] for d in cdj_i],
            )
            tree_node = _solve_component(comp_ctx, methods, max_depth, max_nodes, allow_direct)
            if tree_node is not None:
                return dict(andor=True, root_ctx=comp_ctx, tree=tree_node)
        return None

    tree_node = _solve_component(root_ctx, methods, max_depth, max_nodes, allow_direct)
    if tree_node is None:
        return None
    return dict(andor=True, root_ctx=root_ctx, tree=tree_node)


def _has_small_mod_obstruction(e):
    """Return True if polynomial `e = 0` has no solution mod some `m in 2..16` (after dropping `m`-multiples)."""
    for mod in range(2, 17):
        red = {m: c % mod for m, c in e.items() if c % mod != 0}
        vs = sp.variables(red)
        if len(vs) > 3 or mod ** len(vs) > 256:
            continue
        if not any(sp.eval_mod(red, dict(zip(vs, tup)), mod) == 0
                   for tup in product(range(mod), repeat=len(vs))):
            return True
    return False


def _is_native_alias_residue(ctx):
    """Return True if `AdynatosForward` already closes `ctx` natively via `Residues`,
    `Residues.difference`, `Eq.mp`, or `intermediate equality`."""
    if ctx['diseqs'] or ctx['disjs']:
        return False
    # 1. Single-equation small-modulus obstruction.
    if not ctx['ineqs'] and len(ctx['eqs']) == 1 and _has_small_mod_obstruction(ctx['eqs'][0]):
        return True
    # 2. Two-equation difference obstruction (`Adynatos.Residues.difference`) or bare alias `x = y`.
    if not ctx['ineqs'] and len(ctx['eqs']) == 2:
        e0, e1 = ctx['eqs']
        if _has_small_mod_obstruction(sp.sub(e0, e1)) or _has_small_mod_obstruction(sp.add(e0, e1)):
            return True
        for i, e in enumerate(ctx['eqs']):
            if len(e) == 2 and sp.degree(e) == 1 and () not in e and set(e.values()) == {1, -1}:
                vs = sorted(sp.variables(e))
                sub = sp.substitute(ctx['eqs'][1 - i], {vs[0]: sp.var(vs[1])})
                if _has_small_mod_obstruction(sub):
                    return True
    # 3. Squeezed equality (`a ≤ b ∧ b ≤ a`) + small-modulus equation (`intermediate equality`).
    if len(ctx['eqs']) == 1 and len(ctx['ineqs']) == 2:
        g0, g1 = ctx['ineqs']
        if g1 == sp.neg(g0) and len(g0) == 2 and sp.degree(g0) == 1 and () not in g0 and set(g0.values()) == {1, -1}:
            vs = sorted(sp.variables(g0))
            sub = sp.substitute(ctx['eqs'][0], {vs[0]: sp.var(vs[1])})
            if _has_small_mod_obstruction(sub):
                return True
    return False


def discover_context(record, methods=None, *, max_depth=ANDOR_DEPTH, max_nodes=ANDOR_NODES,
                     allow_direct=False):
    """`theorems.py` entrypoint for the full-context AND/OR solver."""
    ctx0 = _parse_ctx(record)
    if _is_native_alias_residue(ctx0):
        return None
    plan = solve_context(record, methods, max_depth=max_depth, max_nodes=max_nodes,
                         allow_direct=allow_direct)
    if plan is None:
        return None
    vars_list = plan['root_ctx']['vars']
    return dict(
        method='compose_andor',
        poly=None,
        variables=[f'x{i}' for i in range(len(vars_list))],
        args=vars_list,
        plan=plan,
    )
