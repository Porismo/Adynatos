"""Reductions between polynomial equations, and full-context AND/OR search.

Two layers live in this module:
  1. Single-equation scaling/mirror chain search (`discover`, `pulled`, `emit`) aimed at
     typed curve methods (`quadratic_identity`, etc.).
  2. Full-context AND/OR solver (`discover_context`, `solve_context`, `emit_context`) over
     arbitrary-variable, arbitrary-degree sparse integer polynomials (`engine/poly.py`),
     reading equations, inequalities, disequalities, and finite disjunctions from `Probe.lean`.
     OR-transforms (`eliminate_linear`, `translate`, `shear`) and AND-splits (`split_disjunction`,
     `split_product_zero`, `split_divisor_const`, `split_interval`, `split_sign`, `split_residue`)
     compose multiplicatively with every leaf closer (`algebraic_cert`, `lrat`, small-modulus
     checks, and single-equation Diophantine methods from `registry`).
"""
from itertools import product
import math

import algebraic_cert
import exhaustive
import jump
import lrat
import poly as sp

DEPTH = 2          # reductions in one chain
LIMIT = 10 ** 6    # largest leading coefficient that is scaled away
ANDOR_DEPTH = 3
ANDOR_NODES = 48
MAX_DIVISOR_CONST = 48
MAX_INTERVAL_SPLIT = 9


# ---------------------------------------------------------------------------
# Layer 1: Original scaling/mirror chain reductions (preserved intact)
# ---------------------------------------------------------------------------

def mirror(poly, v):
    """Q(v) = P(-v)."""
    image = {t: c * (-1) ** t.count(v) for t, c in poly.items()}
    return dict(kind='mirror', variable=v, factor=-1, multiplier=1, image=image)


def least_root(a, n):
    """The least b > 0 with a | b^n."""
    b, p = 1, 2
    while p * p <= a:
        e = 0
        while a % p == 0:
            a, e = a // p, e + 1
        b *= p ** -(-e // n)
        p += 1
    return b * a


def scaling(poly, v):
    """The monic Q(V) = (b^n/a) * P(V/b) for the least b > 0 that keeps Q integral, or None.

    P must have one term of top degree n >= 2 in v, the pure power a*v^n with
    1 < |a| <= LIMIT. Q is monic in V when a divides b^n. The coefficient of v^k stays an
    integer when a divides b^(n-k) times it, which holds exactly for the multiples of one
    number. So the least b is a least common multiple, and b = |a| always works. A larger
    b gives the same equation on a coarser lattice: for b' = k*b the image is
    k^n * Q(V/k), and an integer root of that monic polynomial is k times one of Q."""
    n = max(t.count(v) for t in poly)
    if n < 2 or [t for t in poly if t.count(v) == n] != [v * n]:
        return None
    a = poly[v * n]
    if not 1 < abs(a) <= LIMIT:
        return None
    b = least_root(abs(a), n)
    for t, coef in poly.items():
        if t.count(v) < n:
            b = math.lcm(b, least_root(abs(a) // math.gcd(a, coef), n - t.count(v)))
    c = b ** n // a
    image = {t: c * coef // b ** t.count(v) for t, coef in poly.items()}
    return dict(kind='scale', variable=v, factor=b, multiplier=c, image=image)


def images(poly, read):
    """The reductions of a polynomial: the scaling of each variable, then the mirrors.

    A scaling serves to make an equation readable, and its image holds the solutions on a
    coarser lattice. So it is left out when a typed method already reads the polynomial."""
    letters = sorted({v for t in poly for v in t})
    for v in letters:
        step = None if read else scaling(poly, v)
        if step:
            yield step
    for v in letters:
        yield mirror(poly, v)


def shape(poly):
    """The polynomial up to its overall sign."""
    return min(tuple(sorted(poly.items())), tuple(sorted((t, -c) for t, c in poly.items())))


def tree(poly, index):
    """The polynomial as Lean reports one, with each letter at its binder."""
    total = None
    for term, c in poly.items():
        node = c
        for v in sorted(set(term)):
            k = term.count(v)
            node = ['*', node, ['var', index[v]] if k == 1 else ['^', ['var', index[v]], k]]
        total = node if total is None else ['+', total, node]
    return 0 if total is None else total


def statement(poly, variables):
    return f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'


def reread(seed, letters):
    """The polynomial a seed refutes, in the letters of the binders it names."""
    if len(seed['variables']) != len(seed['args']):
        return None
    names = {own: letters[i] for own, i in zip(seed['variables'], seed['args'])}
    return {''.join(sorted(names[v] for v in t)): c for t, c in seed['poly'].items()}


def close(poly, node, letters, typed, searched):
    """The first typed method that takes the image, has not searched it and finds a seed."""
    image, substitution, multiplier, steps = node
    index = {v: i for i, v in enumerate(letters)}
    for method in typed:
        reading = method.view(image)
        if reading is None or method.key(reading) in searched[method.name]:
            continue
        searched[method.name].add(method.key(reading))
        seed = method.find(dict(id='', polynomials=[tree(image, index)], divides=[]))
        if seed is None or reread(seed, letters) != image:
            continue
        # The composed step applies the method's step, so that step must refute the image as read.
        inner, _ = method.module.emit(seed['poly'], seed['variables'], seed['plan'])
        if inner != statement(seed['poly'], seed['variables']):
            continue
        if jump.substitute(image, substitution) != {t: multiplier * c for t, c in poly.items()}:
            continue
        return dict(steps=steps, multiplier=multiplier, image=image,
                    arguments=[substitution[letters[i]] for i in seed['args']], seed=seed)
    return None


def restrict(poly, node, letters, typed, searched):
    """The first typed method with a plan for the polynomial from a scaled image, read on
    the classes that the substitution reaches."""
    image, substitution, multiplier, steps = node
    if not any(step['kind'] == 'scale' for step in steps):
        return None
    for method in typed:
        reading = None if method.given is None else method.view(image)
        if reading is None or method.key(reading) in searched[method.name]:
            continue
        searched[method.name].add(method.key(reading))
        plan = method.given(poly, image, substitution, multiplier)
        if plan:
            return dict(method=method.name, plan=plan, steps=steps)
    return None


def search(poly, letters, typed, depth=DEPTH, close=close):
    """A chain of at most `depth` reductions that ends in the seed of a typed method.

    `letters` holds the letter of each binder, in order. The direct pass has already run
    every method on the polynomial, so its own readings count as searched."""
    searched = {method.name: set() for method in typed}
    for method in typed:
        reading = method.view(poly)
        if reading is not None:
            searched[method.name].add(method.key(reading))
    seen = {shape(poly)}
    frontier = [(poly, {v: {v: 1} for v in letters}, 1, [])]
    for _ in range(depth):
        following = []
        for image, substitution, multiplier, steps in frontier:
            read = any(method.view(image) is not None for method in typed)
            for step in images(image, read):
                if shape(step['image']) in seen:
                    continue
                seen.add(shape(step['image']))
                v = step['variable']
                moved = dict(substitution)
                moved[v] = {t: c * step['factor'] for t, c in substitution[v].items()}
                record = {k: step[k] for k in ('kind', 'variable', 'factor', 'multiplier')}
                node = (step['image'], moved, multiplier * step['multiplier'], steps + [record])
                plan = close(poly, node, letters, typed, searched)
                if plan:
                    return plan
                following.append(node)
        frontier = following
    return None


def discover(trees, typed, depth=DEPTH):
    """The seed of a composed step for the first polynomial that has a chain."""
    for t in trees:
        binders = {}
        try:
            poly = jump.read_tree(t, binders)
        except ValueError:
            continue
        letters = list(binders.values())
        plan = search(poly, letters, typed, depth) if poly else None
        if plan:
            return dict(method='compose', poly=poly, variables=''.join(letters),
                        args=list(binders), plan=plan)
    return None


def pulled(trees, typed, depth=DEPTH):
    """The seed of a method for the first polynomial with a scaled image that the method
    settles on the classes its solutions reach. The seed refutes the polynomial itself."""
    for t in trees:
        binders = {}
        try:
            poly = jump.read_tree(t, binders)
        except ValueError:
            continue
        letters = list(binders.values())
        found = search(poly, letters, typed, depth, restrict) if poly else None
        if found:
            return dict(method=found['method'], poly=poly, variables=''.join(letters),
                        args=list(binders), plan=found['plan'], reduced=found['steps'])
    return None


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


def leaves(seed):
    """The seeds whose Lean modules a seed needs."""
    if seed.get('method') == 'compose':
        return [seed['plan']['seed']]
    if seed.get('method') == 'compose_andor':
        out = [dict(method='algebraic_cert')]
        _collect_andor_leaves(seed['plan']['tree'], out)
        return out
    return [seed]


def emit(poly, variables, plan):
    """The multiplier times the equation is the image equation at the substituted arguments."""
    if plan.get('andor'):
        return emit_context(plan)
    inner = plan['seed']
    arguments = ' '.join(f'({jump.expr(p)})' for p in plan['arguments'])
    proof = (f'intro {" ".join(variables)} eq\n'
             f'exact {inner["name"]} {arguments} (by linear_combination ({plan["multiplier"]}) * eq)')
    return statement(poly, variables), proof


# ---------------------------------------------------------------------------
# Layer 2: Full-context AND/OR solver over arbitrary-var/degree sparse polys
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Lean emission for full-context AND/OR proof trees
# ---------------------------------------------------------------------------

def _poly_to_residue_form(p, var_pos):
    """Translate sparse polynomial `p` into an `Adynatos.Residues.Form ℤ` expression."""
    if not p:
        return '.lit 0'
    terms = []
    for mono, c in sorted(p.items()):
        parts = [f'.lit ({c} : ℤ)'] if (c != 1 or not mono) else []
        for v, e in mono:
            vt = f'.var {var_pos[v]}'
            parts.append(vt if e == 1 else f'.pow ({vt}) {e}')
        t = parts[0]
        for nxt in parts[1:]:
            t = f'.mul ({t}) ({nxt})'
        terms.append(t)
    acc = terms[0]
    for nxt in terms[1:]:
        acc = f'.add ({acc}) ({nxt})'
    return acc


def _emit_andor_node(node, ctx, vnames, eq_hs, ineq_hs, diseq_hs, disj_hs, pad, uid):
    """Emit Lean tactic lines closing `False` from the current context hypotheses."""
    kind = node['kind']

    if kind == 'const_eq':
        hn = eq_hs[node['idx']]
        return [f'{pad}exact Adynatos.AlgebraicCert.nullstellensatz_unsat (by norm_num : ({node["val"]} : ℤ) ≠ 0) {hn}']
    if kind == 'const_ineq':
        hn = ineq_hs[node['idx']]
        return [f'{pad}linarith only [{hn}]']
    if kind == 'const_diseq':
        hn = diseq_hs[node['idx']]
        return [f'{pad}exact {hn} rfl']
    if kind == 'const_disj':
        hn = disj_hs[node['idx']]
        return [f'{pad}exact {hn}']

    if kind == 'mod_eq':
        hn = eq_hs[node['idx']]
        mod = node['mod']
        vs = node['vars']
        var_pos = {v: i for i, v in enumerate(vs)}
        form_s = _poly_to_residue_form(node['poly'], var_pos)
        xs_s = '[' + ', '.join(vnames[v] for v in vs) + ']'
        return [
            f'{pad}exact Adynatos.Residues.rejectShared {mod} ({form_s}) (.lit 0) {xs_s} '
            f'(by decide) '
            f'(by change Adynatos.Residues.allApart {mod} ({form_s}) (.lit 0) {len(vs)} [] = true; decide +kernel) '
            f'(by simp only [Adynatos.Residues.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; linear_combination {hn})',
        ]

    if kind == 'algebraic_leaf':
        # Inline proof using `algebraic_cert.emit` as a local `have`!
        p = node['plan']
        sub_prop, sub_proof = algebraic_cert.emit(None, None, p)
        tag = uid[0]
        uid[0] += 1
        # Map the sub-lemma's arguments (variables + used eqs + used ineqs) from current scope!
        sub_vars = p['vars_list']
        # Determine used eqs/ineqs identically to `algebraic_cert.emit`:
        sk = p['kind']
        used_eqs, used_ineqs = [], []
        if sk == 'ilp':
            used_eqs, used_ineqs = list(p['eq_indices']), list(p['ineq_indices'])
        elif sk == 'sos_direct':
            if p['source_kind'] == 'eq':
                used_eqs = [p['source_idx']]
            else:
                used_ineqs = [p['source_idx']]
        elif sk == 'sos_ilp':
            eq_set = set(p['ilp']['eq_indices'])
            ineq_set = {idx for idx in p['ilp']['ineq_indices'] if idx < p['base_ineq_count']}
            for d in p['derived']:
                if d['source_kind'] == 'eq':
                    eq_set.add(d['source_idx'])
                else:
                    ineq_set.add(d['source_idx'])
            used_eqs, used_ineqs = sorted(eq_set), sorted(ineq_set)
        elif sk in ('nullstellensatz', 'nullstellensatz_mod'):
            used_eqs = [i for i, q in zip(p['eq_indices'], p['cofactors']) if q] or list(p['eq_indices'])
        call_args = [vnames[v] for v in sub_vars] + [eq_hs[i] for i in used_eqs] + [ineq_hs[j] for j in used_ineqs]
        L = [f'{pad}have hleaf_{tag} : {sub_prop} := by']
        L += [f'{pad}  {ln}' for ln in sub_proof.splitlines()]
        L.append(f'{pad}exact hleaf_{tag} ' + ' '.join(call_args))
        return L

    if kind == 'lrat_leaf':
        p = node['plan']
        sub_prop, sub_proof = lrat.emit(None, None, p)
        tag = uid[0]
        uid[0] += 1
        # Collect used hyps identically to `lrat.emit`:
        domains = p['domains']
        used_eqs, used_ineqs, used_diseqs, used_disjs = set(), set(), set(), set()
        for v in p['vars_list']:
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
        for j in p['clause_just']:
            if j[0] == 'eq':
                used_eqs.add(j[1])
            elif j[0] == 'ineq':
                used_ineqs.add(j[1])
            elif j[0] == 'diseq':
                used_diseqs.add(j[1])
        call_args = (
            [vnames[v] for v in p['vars_list']]
            + [eq_hs[i] for i in sorted(used_eqs)]
            + [ineq_hs[j] for j in sorted(used_ineqs)]
            + [diseq_hs[k] for k in sorted(used_diseqs)]
            + [disj_hs[d] for d in sorted(used_disjs)]
        )
        L = [f'{pad}have hleaf_{tag} : {sub_prop} := by']
        L += [f'{pad}  {ln}' for ln in sub_proof.splitlines()]
        L.append(f'{pad}exact hleaf_{tag} ' + ' '.join(call_args))
        return L

    if kind == 'registry_leaf':
        seed = node['seed']
        hn = eq_hs[node['eq_idx']]
        args_s = ' '.join(vnames[v] for v in seed['args'])
        return [f'{pad}exact {seed["name"]} {args_s} (by first | linear_combination {hn} | linear_combination -({hn}))']

    # Zero-copy hypothesis transport: reuse parent hypothesis handles directly whenever
    # a constraint is syntactically unchanged and has no content division!
    def transport_hyps_safe(child_ctx, ch_vnames, hsub_name, drop_disj=None, content_divs=None, extra_eq_hs=(), extra_ineq_hs=()):
        tag = uid[0]
        uid[0] += 1
        lines = []
        new_eq_hs = []
        c_idx = 0
        for idx_new, (e_new, src) in enumerate(zip(child_ctx['eqs'], child_ctx['eq_src'])):
            if src == -1:
                new_eq_hs.append(extra_eq_hs[c_idx])
                c_idx += 1
                continue
            g = content_divs[idx_new] if content_divs else 1
            if g == 1 and e_new == ctx['eqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(e_new))):
                new_eq_hs.append(eq_hs[src])
                continue
            en = f'he_{tag}_{idx_new}'
            e_str = sp.to_lean(e_new, ch_vnames)
            if g > 1:
                lines += [
                    f'{pad}have {en} : {e_str} = 0 := by',
                    f'{pad}  apply mul_left_cancel₀ (by norm_num : ({g} : ℤ) ≠ 0)',
                    f'{pad}  have h0 : ({g} : ℤ) * ({e_str}) = {sp.to_lean(ctx["eqs"][src], vnames)} := by '
                    + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                    f'{pad}  rw [h0, {eq_hs[src]}, mul_zero]',
                ]
            else:
                lines += [
                    f'{pad}have {en} : {e_str} = 0 := by',
                    f'{pad}  have h0 : {e_str} = {sp.to_lean(ctx["eqs"][src], vnames)} := by '
                    + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                    f'{pad}  rw [h0, {eq_hs[src]}]',
                ]
            new_eq_hs.append(en)
        new_ineq_hs = []
        ci_idx = 0
        for idx_new, (g_new, src) in enumerate(zip(child_ctx['ineqs'], child_ctx['ineq_src'])):
            if src == -1:
                new_ineq_hs.append(extra_ineq_hs[ci_idx])
                ci_idx += 1
                continue
            if g_new == ctx['ineqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(g_new))):
                new_ineq_hs.append(ineq_hs[src])
                continue
            gn = f'hi_{tag}_{idx_new}'
            g_str = sp.to_lean(g_new, ch_vnames)
            lines += [
                f'{pad}have {gn} : (0 : ℤ) ≤ {g_str} := by',
                f'{pad}  have h0 : {g_str} = {sp.to_lean(ctx["ineqs"][src], vnames)} := by '
                + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                f'{pad}  rw [h0]; exact {ineq_hs[src]}',
            ]
            new_ineq_hs.append(gn)
        new_diseq_hs = []
        for idx_new, (d_new, src) in enumerate(zip(child_ctx['diseqs'], child_ctx['diseq_src'])):
            if d_new == ctx['diseqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(d_new))):
                new_diseq_hs.append(diseq_hs[src])
                continue
            dn = f'hd_{tag}_{idx_new}'
            d_str = sp.to_lean(d_new, ch_vnames)
            lines += [
                f'{pad}have {dn} : {d_str} ≠ 0 := by',
                f'{pad}  have h0 : {d_str} = {sp.to_lean(ctx["diseqs"][src], vnames)} := by '
                + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                f'{pad}  rw [h0]; exact {diseq_hs[src]}',
            ]
            new_diseq_hs.append(dn)
        new_disj_hs = [h for idx, h in enumerate(disj_hs)
                       if idx != drop_disj and ctx['disjs'][idx]['var'] in child_ctx['vars']]
        return lines, new_eq_hs, new_ineq_hs, new_diseq_hs, new_disj_hs

    if kind == 'eliminate':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        expr_s = sp.to_lean(node['expr'], vnames)
        hsub = f'helim_{tag}'
        L = [f'{pad}have {hsub} : {vn} = {expr_s} := by linear_combination ({node["sign"]} : ℤ) * {eq_hs[node["eq_idx"]]}']
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'translate':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        un = f'u_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = un
        hsub = f'htr_{tag}'
        L = [
            f'{pad}set {un} : ℤ := {vn} + ({node["shift"]} : ℤ)',
            f'{pad}have {hsub} : {vn} = {un} - ({node["shift"]} : ℤ) := by omega',
        ]
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], ch_vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'shear':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        on = vnames[node['other']]
        un = f'u_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = un
        hsub = f'hsh_{tag}'
        L = [
            f'{pad}set {un} : ℤ := {vn} + ({node["k"]} : ℤ) * {on}',
            f'{pad}have {hsub} : {vn} = {un} - ({node["k"]} : ℤ) * {on} := by ring',
        ]
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], ch_vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'split_disj':
        tag = uid[0]
        uid[0] += 1
        hdj = disj_hs[node['disj_idx']]
        hs_br = [f'hdj_{tag}_{k}' for k in range(len(node['children']))]
        L = [f'{pad}rcases {hdj} with ' + ' | '.join(hs_br)]
        for k, ch in enumerate(node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, hs_br[k], drop_disj=node['disj_idx'])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_product':
        tag = uid[0]
        uid[0] += 1
        f1_s = sp.to_lean(node['F1'], vnames)
        f2_s = sp.to_lean(node['F2'], vnames)
        he = eq_hs[node['eq_idx']]
        hf1, hf2 = f'hfac1_{tag}', f'hfac2_{tag}'
        L = [
            f'{pad}have hprod_{tag} : ({f1_s}) * ({f2_s}) = 0 := by linear_combination {he}',
            f'{pad}rcases mul_eq_zero.mp hprod_{tag} with {hf1} | {hf2}',
        ]
        for hf, ch in zip((hf1, hf2), node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_eq_hs=(hf,))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_divisor':
        tag = uid[0]
        uid[0] += 1
        l1_s = sp.to_lean(node['L1'], vnames)
        l2_s = sp.to_lean(node['L2'], vnames)
        C = node['C']
        divs = node['divs']
        he = eq_hs[node['eq_idx']]
        ds_s = '[' + ', '.join(f'({d} : ℤ)' for d in divs) + ']'
        hs_br = [f'hdiv_{tag}_{k}' for k in range(len(divs))]
        L = [
            f'{pad}have hmul_{tag} : ({l1_s}) * ({l2_s}) = ({C} : ℤ) := by linear_combination {he}',
            f'{pad}have hdivs_{tag} := Adynatos.AlgebraicCert.divisors_of_mul_eq (ds := {ds_s}) (by norm_num) hmul_{tag} (by decide +kernel)',
            f'{pad}simp only [List.mem_cons, List.not_mem_nil, or_false] at hdivs_{tag}',
            f'{pad}rcases hdivs_{tag} with ' + ' | '.join(hs_br),
        ]
        for k, ch in enumerate(node['children']):
            d, q = ch['div'], ch['quot']
            e1_s = sp.to_lean(sp.sub(node['L1'], sp.const(d)), vnames)
            e2_s = sp.to_lean(sp.sub(node['L2'], sp.const(q)), vnames)
            he1, he2 = f'hdl1_{tag}_{k}', f'hdl2_{tag}_{k}'
            L += [
                f'{pad}· have {he1} : {e1_s} = 0 := by omega',
                f'{pad}  have {he2} : {e2_s} = 0 := by',
                f'{pad}    have : ({d} : ℤ) * ({l2_s}) = ({C} : ℤ) := by rw [← {hs_br[k]}]; exact hmul_{tag}',
                f'{pad}    omega',
            ]
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_eq_hs=(he1, he2))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_interval':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        dom = node['dom']
        vals = dom['vals']
        alts = ' ∨ '.join(f'{vn} = ({val} : ℤ)' for val in vals)
        hs_br = [f'hiv_{tag}_{k}' for k in range(len(vals))]
        L = []
        if dom['kind'] == 'sos_box':
            sb = dom['sos']
            a, B_av, B, M, K = sb['a'], sb['B_av'], sb['bound'], sb['M'], sb['K']
            S_expr = algebraic_cert._emit_sq_sum(sb['squares'], vnames)
            if sb['source_kind'] == 'eq':
                hn = eq_hs[sb['source_idx']]
                L += [
                    f'{pad}have hbox_{tag} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'{pad}  have hS : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'{pad}  have hid : (({a} : ℤ) * {vn}) ^ 2 + ({S_expr}) = ({M} : ℤ) := by linear_combination ({K * sb["sign"]} : ℤ) * {hn}',
                    f'{pad}  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    f'{pad}  omega',
                ]
            else:
                hn = ineq_hs[sb['source_idx']]
                g_str = sp.to_lean(ctx['ineqs'][sb['source_idx']], vnames)
                L += [
                    f'{pad}have hbox_{tag} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'{pad}  have hS : (0 : ℤ) ≤ ({K} : ℤ) * ({g_str}) + ({S_expr}) := by',
                    f'{pad}    have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'{pad}    linarith only [{hn}, hsq]',
                    f'{pad}  have hid : (({a} : ℤ) * {vn}) ^ 2 + (({K} : ℤ) * ({g_str}) + ({S_expr})) = ({M} : ℤ) := by ring',
                    f'{pad}  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    f'{pad}  omega',
                ]
        L += [
            f'{pad}have hmem_{tag} : {alts} := by omega',
            f'{pad}rcases hmem_{tag} with ' + ' | '.join(hs_br),
        ]
        for k, ch in enumerate(node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, hs_br[k])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_sign':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        h0, hp, hn = f'hsgn0_{tag}', f'hsgnp_{tag}', f'hsgnn_{tag}'
        pos_s = sp.to_lean(sp.sub(sp.var(node['var']), sp.const(1)), vnames)
        neg_s = sp.to_lean(sp.sub(sp.neg(sp.var(node['var'])), sp.const(1)), vnames)
        L = [f'{pad}rcases Adynatos.AlgebraicCert.split_sign {vn} with {h0} | {hp} | {hn}']
        for idx_s, ch in enumerate(node['children']):
            if idx_s == 0:
                L.append(f'{pad}·')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, h0)
            elif idx_s == 1:
                hp_norm = f'hsgnpn_{tag}'
                L.append(f'{pad}· have {hp_norm} : (0 : ℤ) ≤ {pos_s} := by linarith only [{hp}]')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_ineq_hs=(hp_norm,))
            else:
                hn_norm = f'hsgnnn_{tag}'
                L.append(f'{pad}· have {hn_norm} : (0 : ℤ) ≤ {neg_s} := by linarith only [{hn}]')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_ineq_hs=(hn_norm,))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_residue':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        qn = f'q_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = qn
        L = [f'{pad}rcases Int.emod_two_eq_zero_or_one {vn} with hrem_{tag} | hrem_{tag}']
        for ch in node['children']:
            r = ch['rem']
            hsub = f'hres_{tag}_{r}'
            L += [
                f'{pad}· obtain ⟨{qn}, {hsub}⟩ : ∃ {qn} : ℤ, {vn} = 2 * {qn} + ({r} : ℤ) := ⟨{vn} / 2, by omega⟩',
            ]
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], ch_vnames, hsub,
                                                             content_divs=ch['content_divs'])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    raise ValueError(f'unknown AND/OR node kind {kind!r}')


def emit_context(plan):
    """Emit `(prop_str, proof_str)` for a full-context AND/OR proof tree."""
    ctx = plan['root_ctx']
    vars_list = ctx['vars']
    vnames = {v: f'x{i}' for i, v in enumerate(vars_list)}
    hyps = []
    eq_hs, ineq_hs, diseq_hs, disj_hs = [], [], [], []
    for i, e in enumerate(ctx['eqs']):
        hyps.append(f'({sp.to_lean(e, vnames)} = 0)')
        eq_hs.append(f'heq{i}')
    for j, g in enumerate(ctx['ineqs']):
        hyps.append(f'((0 : ℤ) ≤ {sp.to_lean(g, vnames)})')
        ineq_hs.append(f'hin{j}')
    for k, d in enumerate(ctx['diseqs']):
        hyps.append(f'({sp.to_lean(d, vnames)} ≠ 0)')
        diseq_hs.append(f'hneq{k}')
    for idx, dj in enumerate(ctx['disjs']):
        vn = vnames[dj['var']]
        alts = ' ∨ '.join(f'{vn} = ({c} : ℤ)' for c in dj['values'])
        hyps.append(f'({alts})')
        disj_hs.append(f'hdj{idx}')

    vdecl = ' '.join(vnames[v] for v in vars_list)
    prefix = f'∀ {vdecl} : ℤ, ' if vdecl else ''
    prop = prefix + ''.join(f'{h} → ' for h in hyps) + 'False'
    intros = [vnames[v] for v in vars_list] + eq_hs + ineq_hs + diseq_hs + disj_hs
    body = _emit_andor_node(plan['tree'], ctx, vnames, eq_hs, ineq_hs, diseq_hs, disj_hs, '', [0])
    proof = '\n'.join([f'intro {" ".join(intros)}'] + body)
    return prop, proof
