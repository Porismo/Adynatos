"""Polynomial algebra, norm forms and bounded factorization for cubic curves."""
import cmath
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm

RHO_STEPS = 50000
DETERMINISTIC_MR_LIMIT = 3317044064679887385961981


# Univariate polynomials over Q: coefficient lists, lowest degree first, no trailing zeros.
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q, s=1):
    r = [0] * max(len(p), len(q))
    for i, c in enumerate(p):
        r[i] += c
    for i, c in enumerate(q):
        r[i] += s * c
    return trim(r)


def mul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def scale(p, c):
    return trim([c * a for a in p])


def peval(p, x):
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v


def divmod_(p, q):
    p = [Fraction(c) for c in p]
    out = [Fraction(0)] * max(len(p) - len(q) + 1, 0)
    while p and len(p) >= len(q):
        c = p[-1] / q[-1]
        k = len(p) - len(q)
        out[k] = c
        for i, b in enumerate(q):
            p[i + k] -= c * b
        p = trim(p)
    return trim(out), p


def monic(p):
    return [Fraction(c) / p[-1] for c in p]


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, divmod_(a, b)[1]
    return monic(a) if a else []


def ext_gcd(a, b):
    """g, s, t with s*a + t*b = g and g monic."""
    r0, r1 = trim([Fraction(c) for c in a]), trim([Fraction(c) for c in b])
    s0, s1, t0, t1 = [Fraction(1)], [], [], [Fraction(1)]
    while r1:
        q, r = divmod_(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, add(s0, mul(q, s1), -1)
        t0, t1 = t1, add(t0, mul(q, t1), -1)
    lead = r0[-1]
    return [c / lead for c in r0], [c / lead for c in s0], [c / lead for c in t0]


def deriv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def squarefree(p):
    """Yun's algorithm: (monic factor, multiplicity) pairs."""
    p = monic(trim(p))
    out = []
    if len(p) <= 1:
        return out
    a = pgcd(p, deriv(p))
    b = divmod_(p, a)[0]
    d = add(divmod_(deriv(p), a)[0], deriv(b), -1)
    i = 1
    while len(b) > 1:
        a = pgcd(b, d)
        b = divmod_(b, a)[0]
        d = add(divmod_(d, a)[0], deriv(b), -1)
        if len(a) > 1:
            out.append((a, i))
        i += 1
    return out


# Polynomials in x and y: {(i, j): c} for c*x^i*y^j.
def b_add(p, q, s=1):
    r = dict(p)
    for k, c in q.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c}


def b_mul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + a * b
    return {k: c for k, c in r.items() if c}


def b_x(p):
    return {(i, 0): c for i, c in enumerate(p) if c}


def as_y(p):
    """Coefficients in y, each a polynomial in x."""
    cs = [[] for _ in range(max((j for _, j in p), default=-1) + 1)]
    for (i, j), c in p.items():
        cs[j] = add(cs[j], [0] * i + [c])
    return cs


def from_y(cs):
    return {(i, j): c for j, cf in enumerate(cs) for i, c in enumerate(cf) if c}


def compile_mod(p, m):
    """Compile a bivariate polynomial `{(i, j): c}` modulo `m` into a fast evaluator `f(x, y)`."""
    max_j = 0
    max_i = 0
    for (i, j), c in p.items():
        if c % m:
            if j > max_j:
                max_j = j
            if i > max_i:
                max_i = i
    if max_j <= 2 and max_i <= 2:
        # Specialized loop-free closures for linear/quadratic H = q*y^2 + B(x)*y + C(x) (99% of calls).
        c00 = p.get((0, 0), 0) % m
        c10 = p.get((1, 0), 0) % m
        c20 = p.get((2, 0), 0) % m
        c01 = p.get((0, 1), 0) % m
        c11 = p.get((1, 1), 0) % m
        c21 = p.get((2, 1), 0) % m
        c02 = p.get((0, 2), 0) % m
        c12 = p.get((1, 2), 0) % m
        c22 = p.get((2, 2), 0) % m
        if max_j == 1 and c11 == 0 and c21 == 0:
            if c20 == 0:
                return lambda x, y, _c00=c00, _c10=c10, _c01=c01, _m=m: (_c01 * y + _c10 * x + _c00) % _m
            return lambda x, y, _c00=c00, _c10=c10, _c20=c20, _c01=c01, _m=m: (_c01 * y + (_c20 * x + _c10) * x + _c00) % _m
        if max_j == 2 and c12 == 0 and c22 == 0 and c21 == 0:
            return lambda x, y, _c00=c00, _c10=c10, _c20=c20, _c01=c01, _c11=c11, _c02=c02, _m=m: (
                (_c02 * y + _c11 * x + _c01) * y + (_c20 * x + _c10) * x + _c00
            ) % _m
    # General Horner-in-y, Horner-in-x evaluator (zero pow() calls).
    rows = []
    for j in range(max_j, -1, -1):
        row = [p.get((i, j), 0) % m for i in range(max_i, -1, -1)]
        while row and row[0] == 0:
            row.pop(0)
        rows.append(tuple(row))
    rows = tuple(rows)

    def _eval(x, y, _rows=rows, _m=m):
        xm = x % _m
        ym = y % _m
        acc = 0
        for row in _rows:
            v = 0
            for c in row:
                v = (v * xm + c) % _m
            acc = (acc * ym + v) % _m
        return acc

    return _eval


def eval_compiled(ev, x, y, m):
    """Evaluate a `compile_mod(p, m)` compiled evaluator at `(x, y)`."""
    return ev(x, y)


def value(p, x, y, m):
    return sum(c * pow(x, i, m) * pow(y, j, m) for (i, j), c in p.items()) % m


def reduce_y(num, F):
    """Quotient and remainder of num by F, which is monic of degree 3 in y."""
    n = as_y(num)
    f = as_y(F)
    q = [[] for _ in range(max(len(n) - 3, 0))]
    for j in range(len(n) - 1, 2, -1):
        c = n[j]
        if c:
            q[j - 3] = c
            for i in range(4):
                n[j - 3 + i] = add(n[j - 3 + i], mul(c, f[i]), -1)
    return from_y(q), from_y(n[:3])


# The curve.
def _monic_cubic(poly, min_deg, max_deg=None):
    """(x, y, sigma, F) with F = sigma*poly = y^3 + a(x)*y^2 + b(x)*y + c(x),
    where c has degree n in `[min_deg, max_deg]` and no term has higher degree in x."""
    vs = sorted({v for t in poly for v in t})
    if len(vs) != 2:
        return None
    for yv in vs:
        xv = vs[1] if yv == vs[0] else vs[0]
        F = {}
        for t, c in poly.items():
            k = (t.count(xv), t.count(yv))
            F[k] = F.get(k, 0) + c
        F = {k: c for k, c in F.items() if c}
        top = [(k, c) for k, c in F.items() if k[1] >= 3]
        if len(top) != 1 or top[0][0] != (0, 3) or abs(top[0][1]) != 1:
            continue
        n = max(i for i, _ in F)
        if n < min_deg or (max_deg is not None and n > max_deg) or (n, 0) not in F:
            continue
        sigma = top[0][1]
        return xv, yv, sigma, {k: sigma * c for k, c in F.items()}
    return None


def curve(poly):
    """(x, y, sigma, F) with F = sigma*poly = y^3 + a(x)*y^2 + b(x)*y + c(x), where c has
    degree n >= 4 and no term has a higher degree in x."""
    return _monic_cubic(poly, 4)


def cubic_curve(poly):
    """(x, y, sigma, F) with F = sigma*poly = y^3 + a(x)*y^2 + b(x)*y + c(x), degree n == 3 in x."""
    return _monic_cubic(poly, 3, 3)


def quad_curve(poly):
    """(x, y, A, B_x, C_x, D_x, F_orig) for a quadratic-in-y curve A*y^2 + B(x)*y + C(x) = 0
    with A != 0 and degree in x >= 3, normalized to Z^2 = D(x) via Z = 2*A*y + B(x)."""
    vs = sorted({v for t in poly for v in t})
    if len(vs) != 2:
        return None
    for yv in vs:
        xv = vs[1] if yv == vs[0] else vs[0]
        F = {}
        for t, c in poly.items():
            k = (t.count(xv), t.count(yv))
            F[k] = F.get(k, 0) + c
        F = {k: c for k, c in F.items() if c}
        max_y = max(j for _, j in F)
        if max_y != 2:
            continue
        top = [(k, c) for k, c in F.items() if k[1] == 2]
        if len(top) != 1 or top[0][0] != (0, 2):
            continue
        n = max(i for i, _ in F)
        if n < 3:
            continue
        A = top[0][1]
        cs = as_y(F)
        B = cs[1] if len(cs) > 1 else []
        C = cs[0] if len(cs) > 0 else []
        D = add(mul(B, B), scale(C, -4 * A))
        if len(D) < 4:
            continue
        return xv, yv, A, B, C, D, F
    return None


def search_key(F):
    """A name for the curve F that it shares with F(-x, y), which the search treats alike.

    The candidates H are closed under x -> -x, so both curves have the same identities at
    the same heights. They are not closed under y -> -y: a linear H = alpha*y + beta(x) is
    tried with alpha > 0 only, so F(x, -y) is another search."""
    mirrored = {(i, j): c * (-1) ** i for (i, j), c in F.items()}
    return min(tuple(sorted(F.items())), tuple(sorted(mirrored.items())))


def parts(F):
    cs = as_y(F)
    return cs[2], cs[1], cs[0]


def norm(abc, cand):
    """r(x) with H*T0 = r on the curve, for H = alpha*y + beta or q*y^2 + B*y + C."""
    a, b, c = abc
    if len(cand) == 2:
        alpha, beta = cand
        t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
        return add(mul(beta, t0), scale(c, -alpha ** 3))
    q, B, C = cand
    L = add(add(scale(b, q * q), scale(C, -q)), add(scale(mul(a, B), -q), mul(B, B)))
    M = add(add(scale(c, q * q), scale(mul(a, C), -q)), mul(B, C))
    return add(add(scale(mul(M, M), q), scale(mul(mul(B, L), M), -1)), mul(C, mul(L, L)))


def cofactor_T0(abc, cand):
    a, b, _ = abc
    if len(cand) == 2:
        alpha, beta = cand
        t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
        t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
        return from_y([t0, t1, [alpha * alpha]])
    q, B, C = cand
    L = add(add(scale(b, q * q), scale(C, -q)), add(scale(mul(a, B), -q), mul(B, B)))
    M = add(add(scale(abc[2], q * q), scale(mul(a, C), -q)), mul(B, C))
    S = from_y([add(scale(a, q), B, -1), [q]])
    inner = from_y([add(mul(B, L), scale(M, -q)), scale(L, q)])
    return b_add(b_x(mul(L, L)), b_mul(S, inner))


def as_H(cand):
    if len(cand) == 2:
        return b_add({(0, 1): cand[0]}, b_x(cand[1]))
    q, B, C = cand
    return b_add(b_add({(0, 2): q}, from_y([[], B])), b_x(C))


def taylor(p, x0, s=1):
    """Coefficients of p(x0 + s*t) in t."""
    out = []
    for c in reversed(p):
        out = add(mul(out, [x0, s]), [c])
    return out


def discriminant(abc):
    """The discriminant in y of y^3 + a*y^2 + b*y + c, a polynomial in x."""
    a, b, c = abc
    out = []
    for t in (mul(mul(a, a), mul(b, b)), scale(mul(b, mul(b, b)), -4), scale(mul(mul(a, mul(a, a)), c), -4),
              scale(mul(c, c), -27), scale(mul(a, mul(b, c)), 18)):
        out = add(out, t)
    return out


# Norm forms kappa*r = U^2 + d*V^2.
def roots(p):
    p = [complex(c) for c in trim(p)]
    n = len(p) - 1
    if n < 1:
        return []
    p = [c / p[-1] for c in p]
    radius = 1 + max(abs(c) for c in p[:-1])
    z = [radius * 0.5 * cmath.exp(2j * cmath.pi * (k + 0.25) / n) for k in range(n)]
    dp = [k * p[k] for k in range(1, n + 1)]
    for _ in range(500):
        worst = 0
        for i in range(n):
            dv = peval(dp, z[i])
            if dv == 0:
                z[i] += 1e-6
                continue
            ratio = peval(p, z[i]) / dv
            s = sum(1 / (z[i] - z[j]) for j in range(n) if j != i and z[i] != z[j])
            off = ratio / (1 - ratio * s)
            z[i] -= off
            worst = max(worst, abs(off) / max(1, abs(z[i])))
        if worst < 1e-14:
            break
    return z


def rational(z, den=10 ** 6, tol=1e-6):
    if abs(z.imag) > tol * max(1, abs(z)):
        return None
    fr = Fraction(z.real).limit_denominator(den)
    return fr if abs(fr - z.real) <= tol * max(1, abs(z.real)) else None


def square_class(fr, bound=10 ** 4):
    """The squarefree integer in the square class of a nonzero rational, if it is small."""
    n = fr.numerator * fr.denominator
    sign, n, out, f = (-1 if n < 0 else 1), abs(n), 1, 2
    while f * f <= n and f < 2000:
        while n % (f * f) == 0:
            n //= f * f
        if n % f == 0:
            out *= f
            n //= f
        f += 1
    if n > 1 and isqrt(n) ** 2 != n:
        out *= n
    return sign * out if out <= bound else None


def integral_form(r, A, ur, vr, d):
    lc = Fraction(r[-1])
    U, V = scale(mul(A, ur), lc), scale(mul(A, vr), lc)
    den = 1
    for c in U + V:
        den = lcm(den, Fraction(c).denominator)
    U, V = [int(Fraction(c) * den) for c in U], [int(Fraction(c) * den) for c in V]
    kappa = lc * den * den
    if kappa.denominator != 1:
        return None
    kappa = int(kappa)
    g = 0
    for c in U + V:
        g = gcd(g, c)
    # Strip any square factor `f^2 | kappa` with `f | g` in O(sqrt(g)) time.
    f = 2
    step = 1
    while f * f <= g:
        if g % f == 0:
            while g % f == 0 and kappa % (f * f) == 0:
                U = [c // f for c in U]
                V = [c // f for c in V]
                kappa //= f * f
                g //= f
            while g % f == 0:
                g //= f
        f += step
        step = 2
    if g > 1 and kappa % (g * g) == 0:
        U = [c // g for c in U]
        V = [c // g for c in V]
        kappa //= g * g
    if add(mul(U, U), scale(mul(V, V), d)) != scale(r, kappa):
        return None
    return kappa, d, trim(U), trim(V)


def _power(p, n):
    out = [Fraction(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


def norm_forms(r, limit=12):
    """Every (kappa, d, U, V) with kappa*r = U^2 + d*V^2 that a split of the roots shows."""
    if len(r) < 2:
        return []
    A, Q = [Fraction(1)], [Fraction(1)]
    for f, e in squarefree(r):
        A = mul(A, [Fraction(1)] if e < 2 else _power(f, e // 2))
        if e % 2:
            Q = mul(Q, f)
    nq = len(Q) - 1
    if nq % 2 or nq == 0 or nq > limit:
        return []
    zs = roots(Q)
    found = {}
    for S in combinations(range(nq), nq // 2):
        if 0 not in S:
            continue
        M, Mp = [1], [1]
        for i in range(nq):
            if i in S:
                M = mul(M, [-zs[i], 1])
            else:
                Mp = mul(Mp, [-zs[i], 1])
        u = [(a + b) / 2 for a, b in zip(M, Mp)]
        delta = [(a - b) / 2 for a, b in zip(M, Mp)]
        ur = [rational(c) for c in u]
        if any(c is None for c in ur):
            continue
        j = max(range(len(delta)), key=lambda k: abs(delta[k]))
        if abs(delta[j]) < 1e-9:
            continue
        t = rational(delta[j] ** 2, den=10 ** 8)
        if not t:
            continue
        sf = square_class(t)
        if sf is None or -sf == -1:
            continue
        d = -sf
        vr = [rational(c / cmath.sqrt(-d)) for c in delta]
        if any(c is None for c in vr):
            continue
        if trim(add(mul(ur, ur), scale(mul(vr, vr), d))) != trim(Q):
            continue
        form = integral_form(r, A, ur, vr, d)
        if form:
            found.setdefault((d, tuple(form[2]), tuple(form[3])), form)
    return list(found.values())


# Integer helpers, Bezout and bounded factorization.
def valuation(n, l):
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


@lru_cache(maxsize=4096)
def _odd_primes_cached(m):
    while m and (m & 1) == 0:
        m >>= 1
    out = []
    f = 3
    while f * f <= m:
        if m % f == 0:
            out.append(f)
            while m % f == 0:
                m //= f
        f += 2
    if m > 1:
        out.append(m)
    return tuple(out)


def odd_primes(n):
    return list(_odd_primes_cached(abs(n)))


def crt(pairs):
    x, m = 0, 1
    for r, n in pairs:
        x, m = x + m * (((r - x) * pow(m, -1, n)) % n), m * n
    return x % m


def bezout(U, V):
    """E*U + G*V = N with integer E, G and positive N, when U and V are coprime."""
    g, s, t = ext_gcd(U, V)
    if len(g) != 1:
        return None
    den = 1
    for c in s + t:
        den = lcm(den, Fraction(c).denominator)
    E, G = [int(Fraction(c) * den) for c in s], [int(Fraction(c) * den) for c in t]
    h = gcd(gcd(*E, *G), den)
    return [c // h for c in E], [c // h for c in G], den // h


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor(n, *, max_prime=None, rho_steps=RHO_STEPS):
    """Prime factors of a positive integer with multiplicity, within a bounded search."""
    if n < 1:
        raise ValueError('expected a positive integer')
    out = []
    for p in range(2, 1000):
        while n % p == 0:
            out.append(p)
            n //= p
        if n == 1:
            return out
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            if m >= DETERMINISTIC_MR_LIMIT or (max_prime is not None and m > max_prime):
                raise ValueError('prime factor exceeds limit')
            out.append(m)
            continue
        split = None
        for c in range(1, 50):
            x = y = 2
            g = 1
            for _ in range(rho_steps):
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = gcd(abs(x - y), m)
                if g != 1:
                    break
            if 1 < g < m:
                split = g
                break
        if split is None:
            raise ValueError('factorisation failed')
        stack.extend((split, m // split))
    return sorted(out)
