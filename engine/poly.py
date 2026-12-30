"""Arbitrary-variable, arbitrary-degree sparse integer polynomials.

A polynomial is a dict mapping a canonical monomial `tuple[tuple[int, int], ...]`
(sorted `(var_id, exponent)` pairs with positive exponents; `()` is the constant term)
to a nonzero integer coefficient. Unlike the fixed-five-letter representation in
`jump.py`, this representation imposes no 5-variable or degree-8 ceiling.
"""
from collections import Counter
from math import gcd

MAX_DEGREE = 32
MAX_TERMS = 4096


def _mul_mono(a, b):
    if not a:
        return b
    if not b:
        return a
    out = {}
    for v, e in a:
        out[v] = e
    for v, e in b:
        out[v] = out.get(v, 0) + e
    return tuple(sorted(out.items()))


def mono_degree(m):
    return sum(e for _, e in m)


def var(v):
    return {((v, 1),): 1}


def const(c):
    return {(): c} if c else {}


def clean(p):
    return {m: c for m, c in p.items() if c}


def add(p, q, s=1):
    out = Counter(p)
    for m, c in q.items():
        out[m] += s * c
    return {m: c for m, c in out.items() if c}


def sub(p, q):
    return add(p, q, -1)


def neg(p):
    return {m: -c for m, c in p.items()}


def scale(p, k):
    return {m: k * c for m, c in p.items()} if k else {}


def mul(p, q, *, max_degree=MAX_DEGREE, max_terms=MAX_TERMS):
    if not p or not q:
        return {}
    out = Counter()
    for ma, ca in p.items():
        da = mono_degree(ma)
        for mb, cb in q.items():
            if da + mono_degree(mb) > max_degree:
                raise ValueError('degree limit')
            out[_mul_mono(ma, mb)] += ca * cb
    res = {m: c for m, c in out.items() if c}
    if len(res) > max_terms:
        raise ValueError('term limit')
    return res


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
    """Substitute {var_id: sparse_poly} into p."""
    out = {}
    for m, c in p.items():
        acc = const(c)
        for v, e in m:
            img = subs[v] if v in subs else var(v)
            acc = mul(acc, pow_(img, e, max_degree=max_degree, max_terms=max_terms),
                      max_degree=max_degree, max_terms=max_terms)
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
        counts = Counter(term)
        m = tuple(sorted((idx[ch], e) for ch, e in counts.items()))
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}
