"""Arbitrary-variable, arbitrary-degree sparse integer polynomials.

A polynomial is a dict mapping a canonical monomial `tuple[tuple[int, int], ...]`
(sorted `(var_id, exponent)` pairs with positive exponents; `()` is the constant term)
to a nonzero integer coefficient. Unlike the fixed-five-letter representation in
`jump.py`, this representation imposes no 5-variable or degree-8 ceiling.
"""
from itertools import product
from math import gcd

MAX_DEGREE = 32
MAX_TERMS = 4096


def _mul_mono(a, b):
    if not a:
        return b
    if not b:
        return a
    out = []
    i, j, na, nb = 0, 0, len(a), len(b)
    while i < na and j < nb:
        va, ea = a[i]
        vb, eb = b[j]
        if va < vb:
            out.append((va, ea))
            i += 1
        elif vb < va:
            out.append((vb, eb))
            j += 1
        else:
            out.append((va, ea + eb))
            i += 1
            j += 1
    if i < na:
        out.extend(a[i:])
    elif j < nb:
        out.extend(b[j:])
    return tuple(out)


def mono_degree(m):
    return sum(e for _, e in m)


def var(v):
    return {((v, 1),): 1}


def const(c):
    return {(): c} if c else {}


def clean(p):
    return {m: c for m, c in p.items() if c}


def add(p, q, s=1):
    out = dict(p)
    for m, c in q.items():
        v = out.get(m, 0) + s * c
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def sub(p, q):
    return add(p, q, -1)


def neg(p):
    return {m: -c for m, c in p.items()}


def scale(p, k):
    return {m: k * c for m, c in p.items()} if k else {}


def mul(p, q, *, max_degree=MAX_DEGREE, max_terms=MAX_TERMS):
    if not p or not q:
        return {}
    q_items = [(mb, cb, mono_degree(mb)) for mb, cb in q.items()]
    out = {}
    for ma, ca in p.items():
        da = mono_degree(ma)
        for mb, cb, db in q_items:
            if da + db > max_degree:
                raise ValueError('degree limit')
            m = _mul_mono(ma, mb)
            v = out.get(m, 0) + ca * cb
            if v:
                out[m] = v
            elif m in out:
                del out[m]
    if len(out) > max_terms:
        raise ValueError('term limit')
    return out


def pow_(p, n, *, max_degree=MAX_DEGREE, max_terms=MAX_TERMS):
    if n < 0 or n > max_degree:
        raise ValueError('exponent limit')
    acc = {(): 1}
    base = p
    k = n
    while k:
        if k & 1:
            acc = mul(acc, base, max_degree=max_degree, max_terms=max_terms)
        k >>= 1
        if k:
            base = mul(base, base, max_degree=max_degree, max_terms=max_terms)
    return acc


def from_tree(t, *, max_degree=MAX_DEGREE, max_terms=MAX_TERMS):
    """Read a JSON expression tree from Probe.lean into a sparse polynomial."""
    if type(t) is int:
        return const(t)
    op = t[0]
    if op == 'var':
        return var(t[1])
    if op == '^':
        return pow_(from_tree(t[1], max_degree=max_degree, max_terms=max_terms),
                    t[2], max_degree=max_degree, max_terms=max_terms)
    a = from_tree(t[1], max_degree=max_degree, max_terms=max_terms)
    b = from_tree(t[2], max_degree=max_degree, max_terms=max_terms)
    if op == '*':
        return mul(a, b, max_degree=max_degree, max_terms=max_terms)
    if op == '+':
        return add(a, b)
    if op == '-':
        return sub(a, b)
    raise ValueError(f'unsupported op {op!r}')


def to_tree(p):
    """Convert a sparse polynomial back to Probe.lean's JSON tree format."""
    if not p:
        return 0
    total = None
    for m, c in sorted(p.items()):
        node = c
        for v, e in m:
            factor = ['var', v] if e == 1 else ['^', ['var', v], e]
            node = ['*', node, factor]
        total = node if total is None else ['+', total, node]
    return total


def variables(p):
    return sorted({v for m in p for v, _ in m})


def degree(p):
    return max((mono_degree(m) for m in p), default=0)


def var_degree(p, v):
    return max((dict(m).get(v, 0) for m in p), default=0)


def content(p):
    return gcd(*p.values()) if p else 0


def primitive(p):
    """Brown (1971) primitive part: return `(prim, g)` with `p = g * prim` and `g >= 1`."""
    if not p:
        return {}, 0
    g = gcd(*p.values())
    if g <= 1:
        return dict(p), 1
    return {m: c // g for m, c in p.items()}, g


def canonical(p, *, signed=False):
    """Caviness (1970) / Goto (1974) canonical hashable key for a sparse polynomial.

    Strips integer content; when `signed=False` (equations `p = 0`), also normalizes
    the leading term's sign so `p` and `-p` hash identically.
    """
    if not p:
        return ()
    prim, _ = primitive(p)
    items = sorted(prim.items())
    if not signed and items[-1][1] < 0:
        items = [(m, -c) for m, c in items]
    return tuple(items)


def connected_components(vars_list, eqs, ineqs=(), diseqs=(), disjs=()):
    """Tarjan (1972) constraint-graph connected components, sorted smallest-first.

    Returns a list of `(comp_vars, eq_idxs, ineq_idxs, diseq_idxs, disj_idxs)`.
    Constant constraints (no variables) are attached to the first component (or a solo component).
    """
    if not vars_list:
        return [([], list(range(len(eqs))), list(range(len(ineqs))),
                 list(range(len(diseqs))), list(range(len(disjs))))]
    adj = {v: set() for v in vars_list}
    eq_vs = [variables(e) for e in eqs]
    in_vs = [variables(g) for g in ineqs]
    di_vs = [variables(d) for d in diseqs]
    dj_vs = [[dj['var']] for dj in disjs]

    for vs in eq_vs + in_vs + di_vs + dj_vs:
        if len(vs) >= 2:
            v0 = vs[0]
            for u in vs[1:]:
                if v0 in adj and u in adj:
                    adj[v0].add(u)
                    adj[u].add(v0)

    seen = set()
    comps = []
    for v in vars_list:
        if v in seen:
            continue
        comp = []
        stack = [v]
        seen.add(v)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        comp.sort()
        cset = set(comp)
        comps.append((
            comp,
            [i for i, vs in enumerate(eq_vs) if vs and cset.issuperset(vs)],
            [i for i, vs in enumerate(in_vs) if vs and cset.issuperset(vs)],
            [i for i, vs in enumerate(di_vs) if vs and cset.issuperset(vs)],
            [i for i, vs in enumerate(dj_vs) if vs and cset.issuperset(vs)],
        ))
    comps.sort(key=lambda c: (len(c[0]), len(c[1]) + len(c[2]) + len(c[3]) + len(c[4])))
    # Attach constant constraints (0 vars) to the first component so they are never dropped.
    c_eqs = [i for i, vs in enumerate(eq_vs) if not vs]
    c_ins = [i for i, vs in enumerate(in_vs) if not vs]
    c_dis = [i for i, vs in enumerate(di_vs) if not vs]
    if c_eqs or c_ins or c_dis:
        v0, e0, i0, d0, j0 = comps[0]
        comps[0] = (v0, sorted(set(e0) | set(c_eqs)), sorted(set(i0) | set(c_ins)),
                    sorted(set(d0) | set(c_dis)), j0)
    return comps


def has_small_witness(vars_list, eqs, ineqs=(), diseqs=(), disjs=(), *, nonzeros=(), radius=3):
    """Fast `< 0.5 ms` integer counterexample screen (Haralick-Elliott / DeMillo-Lipton).

    Returns a concrete satisfying `{var: int}` dict if a small integer solution satisfies
    ALL constraints (`eqs = 0`, `ineqs >= 0`, `diseqs != 0`, `disjs`, `nonzeros`), else None.
    """
    if not vars_list:
        ok = (all(eval_at(e, {}) == 0 for e in eqs)
              and all(eval_at(g, {}) >= 0 for g in ineqs)
              and all(eval_at(d, {}) != 0 for d in diseqs)
              and all(any(eval_at(p, {}) != 0 for p in nz) for nz in nonzeros))
        return {} if ok else None

    def satisfies(env):
        for e in eqs:
            if eval_at(e, env) != 0:
                return False
        for g in ineqs:
            if eval_at(g, env) < 0:
                return False
        for d in diseqs:
            if eval_at(d, env) == 0:
                return False
        for nz in nonzeros:
            if not any(eval_at(p, env) != 0 for p in nz):
                return False
        for dj in disjs:
            if env[dj['var']] not in dj['values']:
                return False
        return True

    disj_map = {}
    for dj in disjs:
        vs = set(dj['values'])
        disj_map[dj['var']] = (disj_map[dj['var']] & vs) if dj['var'] in disj_map else vs
    # Extract tight unary linear bounds `[lo, hi]` if present.
    lo_b = {}
    hi_b = {}
    for g in ineqs:
        if degree(g) == 1:
            cs, c0 = linear_parts(g)
            if len(cs) == 1:
                v, a = next(iter(cs.items()))
                if a > 0:
                    lo = (-c0 + a - 1) // a
                    lo_b[v] = max(lo_b[v], lo) if v in lo_b else lo
                elif a < 0:
                    hi = c0 // (-a)
                    hi_b[v] = min(hi_b[v], hi) if v in hi_b else hi

    # Build small per-variable candidate lists centered around valid bounds.
    max_width = 2 * radius + 1
    cands = []
    for v in vars_list:
        if v in disj_map:
            vals = sorted(disj_map[v])
            if not vals:
                return None
            cands.append(vals[:max_width])
        else:
            lo = lo_b.get(v, -radius)
            hi = hi_b.get(v, radius)
            if lo > hi:
                return None
            span_lo = max(lo, -radius) if v not in lo_b else lo
            span_hi = min(hi, span_lo + 2 * radius)
            if span_hi > hi:
                span_hi = hi
            # Prefer 0, 1, -1, 2, -2, ... inside `[span_lo, span_hi]`.
            vals = sorted(range(span_lo, min(span_hi, span_lo + 2 * radius) + 1), key=lambda x: (abs(x), x))
            if not vals:
                vals = [lo]
            cands.append(vals)

    # Full small grid when product <= 343 (e.g. <= 3 vars with 7 values or 2 vars with 9 values).
    prod_sz = 1
    for cs in cands:
        prod_sz *= len(cs)
        if prod_sz > 343:
            break
    if prod_sz <= 343:
        for tup in product(*cands):
            env = dict(zip(vars_list, tup))
            if satisfies(env):
                return env
        return None

    # For larger variable counts: check a few uniform / seed points + 1-pass coordinate descent.
    seeds = [
        {v: cs[0] for v, cs in zip(vars_list, cands)},
        {v: cs[min(1, len(cs) - 1)] for v, cs in zip(vars_list, cands)},
        {v: cs[-1] for v, cs in zip(vars_list, cands)},
    ]
    for env in seeds:
        if satisfies(env):
            return env
        # Greedy 1-pass coordinate relaxation minimizing squared equation residual + violation.
        cur = dict(env)
        for _ in range(2):
            improved = False
            for v, cs in zip(vars_list, cands):
                best_val = cur[v]
                best_pen = None
                for val in cs:
                    cur[v] = val
                    pen = (sum(abs(eval_at(e, cur)) for e in eqs)
                           + sum(max(0, -eval_at(g, cur)) for g in ineqs)
                           + sum(1 for d in diseqs if eval_at(d, cur) == 0)
                           + sum(1 for nz in nonzeros if all(eval_at(p, cur) == 0 for p in nz)))
                    if pen == 0 and satisfies(cur):
                        return dict(cur)
                    if best_pen is None or pen < best_pen:
                        best_pen = pen
                        best_val = val
                if best_val != env[v]:
                    improved = True
                cur[v] = best_val
            if not improved:
                break
    return None


def is_linear(p):
    return degree(p) <= 1


def linear_parts(p):
    """For a degree <= 1 polynomial, return ({var: coeff}, constant)."""
    coeffs = {}
    c0 = 0
    for m, c in p.items():
        if not m:
            c0 = c
        elif len(m) == 1 and m[0][1] == 1:
            coeffs[m[0][0]] = c
        else:
            raise ValueError('nonlinear polynomial')
    return coeffs, c0


def substitute(p, subs, *, max_degree=MAX_DEGREE, max_terms=MAX_TERMS):
    """Substitute {var_id: sparse_poly} into p, memoizing `(var, exp)` powers."""
    if not p or not subs:
        return dict(p)
    pow_cache = {}
    out = {}
    for m, c in p.items():
        acc = const(c)
        for v, e in m:
            if v in subs:
                key = (v, e)
                pe = pow_cache.get(key)
                if pe is None:
                    pe = pow_(subs[v], e, max_degree=max_degree, max_terms=max_terms)
                    pow_cache[key] = pe
                acc = mul(acc, pe, max_degree=max_degree, max_terms=max_terms)
            else:
                acc = mul(acc, {((v, e),): 1}, max_degree=max_degree, max_terms=max_terms)
        out = add(out, acc)
    return out


def eval_at(p, env):
    total = 0
    for m, c in p.items():
        term = c
        for v, e in m:
            term *= env[v] ** e
        total += term
    return total


def eval_mod(p, env, mod):
    total = 0
    for m, c in p.items():
        term = c % mod
        for v, e in m:
            term = (term * pow(env[v], e, mod)) % mod
        total = (total + term) % mod
    return total


def to_lean(p, names=None):
    """Render a sparse polynomial as a Lean integer expression."""
    if not p:
        return '(0 : ℤ)'
    name = (lambda v: names[v]) if names is not None else (lambda v: f'x{v}')
    parts = []
    for m, c in sorted(p.items()):
        factors = [f'({c} : ℤ)'] if not m else [f'({c})']
        for v, e in m:
            vn = name(v)
            factors.append(vn if e == 1 else f'{vn}^{e}')
        parts.append('*'.join(factors))
    return ' + '.join(parts)


def to_jump(p, var_order):
    """Convert to jump.py's sorted-letter monomial dict when <= 5 variables."""
    if len(var_order) > 5:
        raise ValueError('variable limit')
    letters = {v: 'abcde'[i] for i, v in enumerate(var_order)}
    out = {}
    for m, c in p.items():
        if mono_degree(m) > 8:
            raise ValueError('degree limit')
        term = ''.join(sorted(letters[v] * e for v, e in m))
        out[term] = out.get(term, 0) + c
    return {t: c for t, c in out.items() if c}


def from_jump(jp, var_order):
    """Convert a jump.py sorted-letter monomial dict back to sparse poly."""
    idx = {'abcde'[i]: v for i, v in enumerate(var_order)}
    out = {}
    for term, c in jp.items():
        counts = {}
        for ch in term:
            counts[ch] = counts.get(ch, 0) + 1
        m = tuple(sorted((idx[ch], e) for ch, e in counts.items()))
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}
