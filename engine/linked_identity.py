"""A linked pair of quadratic identities on a cubic curve in y.

In the proofs that accompany arXiv:2610.18916, Grechuk and Go settle some curves
y^3 + a(x)*y^2 + b(x)*y + c(x) = 0 with two identities that hold on the curve,

    P1*T1 = U1^2 + c*P2*V1^2    and    P2*T2 = U2^2 + c'*P1*V2^2,

where U and V depend on x alone and P1, P2 are positive at every integer point. Put
A = -c'*P1 and B = -c*P2. The identities say that A*T_A = R1^2 - B*C1^2 and
B*T_B = R2^2 - A*C2^2, so the Hilbert symbol (A, B) is 1 at every odd prime that divides
neither Bezout constant of (U, V) nor the constant N of a cross identity
l*P1 + m*P2 + n*F = N. The product formula leaves the symbols at 2, at infinity and at
those primes. The signs give the symbol at infinity. At a prime p the residues of A, B,
T_A and T_B modulo a power of p give the symbol in every solution class: from the
valuations and units of A and B when both residues are nonzero, from a unit that is a
square, and otherwise from (A, B) = (T_A, B) = (A, T_B). When the symbols multiply to -1
the curve has no integer point.

The search takes both P linear in y. On P = 0 the other member Q of a pair is a
polynomial h in x up to a constant, so the identity of P asks for a square root of a
constant times h modulo the norm of P. A seed is a line P whose norm r is a quartic, with
a small U whose square modulo r is a multiple of a polynomial W of degree at most 2. Its
partners are sought in the pencil lam*P + mu*W, where the identity of the seed holds by
construction, and the Legendre symbols of W at the points of the curve modulo small
primes screen the pencil before any identity is computed.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isfinite, isqrt, lcm, prod

import dilation
import exhaustive
import jump
from curve_forms import (
    add,
    as_H,
    as_y,
    b_add,
    b_mul,
    b_x,
    bezout,
    cofactor_T0,
    curve,
    deriv,
    divmod_,
    factor,
    from_y,
    mul,
    norm,
    parts,
    peval,
    pgcd,
    reduce_y,
    roots,
    scale,
    square_class,
    taylor,
    trim,
    value,
)

from quadratic_identity import UNITS, _has_small_cubic_point, _linear
from quadratic_identity_emit import NS as QI, _series, lst

NS = 'Adynatos.LinkedIdentity'
HS = 'Adynatos.Hilbert'
SCAN = 40000         # residue pairs Lean reads at one prime: a modulus up to 200
MAX_PRIME = 10 ** 12
# The squarefree gamma tried in U^2 = gamma*h, as the identity search takes its d.
GAMMAS = sorted(prod(c) for k in range(len(UNITS) + 1) for c in combinations(UNITS, k))
CLASSES = [s * g for g in GAMMAS for s in (1, -1)]
_GAMMAS = frozenset(GAMMAS)
DENOMINATOR = 5000   # of a coefficient of a square root U modulo a norm
DIGITS = 100         # of the complex roots of a norm, so that no rounding depends on the machine
NEAR = Decimal(10) ** -40   # a number this near zero or a fraction is taken for it
SEED = 5             # largest height of a seed line
SQUARE = 8           # largest height of the U of a seed
PENCIL = 3           # largest |lam| and |mu| of a partner lam*P + mu*W
PRIMES = [p for p in range(5, 200) if all(p % q for q in range(2, isqrt(p) + 1))]


# The symbols on residues, as the Lean module evaluates them.
def split(p, n, r):
    k = 0
    while k < n and r % p == 0:
        r, k = r // p, k + 1
    return k, r


def leg(p, u):
    return 1 if pow(u % p, p // 2, p) == 1 else -1


def quarter(u, v):
    return -1 if u % 4 == 3 and v % 4 == 3 else 1


def eighth(u):
    return 1 if u % 8 in (1, 7) else -1


def odd_at(p, e, r, s):
    """The symbol at an odd prime p from residues modulo p^e, or 0 when they do not fix it."""
    if (r % p and leg(p, r) == 1) or (s % p and leg(p, s) == 1):
        return 1
    (k, u), (l, v) = split(p, e, r), split(p, e, s)
    if k < e and l < e and u % p and v % p:
        return leg(p, -1) ** (k * l) * leg(p, u) ** l * leg(p, v) ** k
    return 0


def two_at(e, r, s):
    """The symbol at 2 from residues modulo 2^e, or 0 when they do not fix it."""
    if e >= 3 and (r % 8 == 1 or s % 8 == 1):
        return 1
    (k, u), (l, v) = split(2, e, r), split(2, e, s)
    if k + 3 <= e and l + 3 <= e and u % 2 and v % 2:
        return quarter(u, v) * eighth(u) ** l * eighth(v) ** k
    return 0


def settled(p, e, eps, a, b, ta, tb):
    """The residues give the symbol eps, directly or through a cofactor."""
    at = (lambda r, s: two_at(e, r, s)) if p == 2 else (lambda r, s: odd_at(p, e, r, s))
    return at(a, b) == eps or (ta != 0 and at(ta, b) == eps) or (tb != 0 and at(a, tb) == eps)


def local_symbol(F, p, A, B, TA, TB, limit=SCAN):
    """(e, eps): modulo p^e every solution of F has symbol eps, or None. The solutions
    modulo one power are lifted to the next."""
    e = 3 if p == 2 else 1
    m = p ** e
    points = [(x, y) for x in range(m) for y in range(m) if not value(F, x, y, m)]
    while points and m * m <= limit:
        both = {1, -1}
        for x, y in points:
            rs = [value(f, x, y, m) for f in (A, B, TA, TB)]
            both = {eps for eps in both if settled(p, e, eps, *rs)}
            if not both:
                break
        if both:
            return e, max(both)
        points = [(x + i * m, y + j * m) for x, y in points for i in range(p) for j in range(p)
                  if not value(F, x + i * m, y + j * m, m * p)]
        e, m = e + 1, m * p
    return None


# The two identities of a pair.
def _dec(c):
    return Decimal(c.numerator) / c.denominator


def _times(u, v):
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]


def _over(u, v):
    n = v[0] * v[0] + v[1] * v[1]
    return (u[0] * v[0] + u[1] * v[1]) / n, (u[1] * v[0] - u[0] * v[1]) / n


def _at(p, z):
    """The value at the complex z of a polynomial with real coefficients."""
    out = (p[-1], Decimal(0))
    for c in reversed(p[:-1]):
        out = _times(out, z)
        out = (out[0] + c, out[1])
    return out


def _sqrt(w):
    """A complex square root of w."""
    m = (w[0] * w[0] + w[1] * w[1]).sqrt()
    if not m:
        return w
    if w[0] >= 0:
        s = ((m + w[0]) / 2).sqrt()
        return s, w[1] / (2 * s)
    s = ((m - w[0]) / 2).sqrt()
    return abs(w[1]) / (2 * s), (s if w[1] >= 0 else -s)


def _refined(r):
    """The complex roots of r in the precision of the context: Newton steps from the roots
    in floats, which only say where to start, and one more step after the step that
    settles. None when a root does not settle or two of them fall together."""
    p = [_dec(c) for c in r]
    dp = [k * c for k, c in enumerate(p)][1:]
    out = []
    for z in roots(r):
        if not (isfinite(z.real) and isfinite(z.imag)):
            return None
        z, settled = (Decimal(z.real), Decimal(z.imag)), False
        for _ in range(12):
            slope = _at(dp, z)
            if not (slope[0] or slope[1]):
                return None
            step = _over(_at(p, z), slope)
            z = (z[0] - step[0], z[1] - step[1])
            if settled:
                break
            settled = abs(step[0]) + abs(step[1]) <= NEAR * (1 + abs(z[0]) + abs(z[1]))
        else:
            return None
        if any(abs(z[0] - w[0]) + abs(z[1] - w[1]) <= NEAR * (1 + abs(z[0]) + abs(z[1])) for w in out):
            return None
        out.append(z)
    return out


def _read(rest, g, h, gammas):
    """The (gamma, U) that the roots of `rest` give, in the precision of the context and
    before any exact check: U = g*V, with V read at those roots."""
    zs = _refined(rest)
    if zs is None:
        return set()
    zero, one = (Decimal(0), Decimal(0)), (Decimal(1), Decimal(0))
    hd, gd = [_dec(c) for c in h], [_dec(c) for c in g]
    # The Lagrange basis at the roots, each member times a square root of h over g there.
    basis = []
    for i, zi in enumerate(zs):
        num, den = [one], one
        for j, zj in enumerate(zs):
            if j != i:
                low = [_times(zj, c) for c in num] + [zero]
                num = [(a[0] - b[0], a[1] - b[1]) for a, b in zip([zero] + num, low)]
                den = _times(den, (zi[0] - zj[0], zi[1] - zj[1]))
        weight = _over(_sqrt(_at(hd, zi)), _times(den, _at(gd, zi)))
        basis.append([_times(c, weight) for c in num])
    out = set()
    for signs in product((1, -1), repeat=len(zs) - 1):
        signed = list(zip((1,) + signs, basis))
        V = [(sum(s * b[k][0] for s, b in signed), sum(s * b[k][1] for s, b in signed))
             for k in range(len(zs))]
        S = [zero] * (len(V) + len(gd) - 1)
        for a, c in enumerate(gd):
            for b, v in enumerate(V):
                S[a + b] = (S[a + b][0] + c * v[0], S[a + b][1] + c * v[1])
        size = max(abs(c[0]) + abs(c[1]) for c in S)
        for part, sgn in ((0, 1), (1, -1)):
            if any(abs(c[1 - part]) > NEAR * size for c in S):
                continue
            vals = [c[part] for c in S]
            t = max(vals, key=abs) ** 2
            # t = (p/q)^2/|gamma| for a squarefree gamma and a q up to DENOMINATOR.
            T = Fraction(t).limit_denominator(DENOMINATOR ** 2 * GAMMAS[-1])
            if abs(_dec(T) - t) > NEAR * t:
                continue
            gamma = square_class(T, GAMMAS[-1])
            if gamma not in _GAMMAS or (gammas is not None and sgn * gamma not in gammas):
                continue
            root, U = Decimal(gamma).sqrt(), []
            for v in vals:
                fr = Fraction(v * root).limit_denominator(DENOMINATOR)
                if abs(_dec(fr) - v * root) > NEAR * max(1, abs(v * root)):
                    break
                U.append(fr)
            else:
                if U := trim(U):
                    out.add((sgn * gamma, tuple(-c for c in U) if U[-1] < 0 else tuple(U)))
    return out


def square_roots(r, h, gammas=None):
    """Every (gamma, U) with U^2 = gamma*h modulo r, for gamma in GAMMAS of either sign, or
    in `gammas` when given, and a rational U of degree below that of r whose coefficients
    have denominators up to DENOMINATOR. U has a positive leading coefficient, and the
    list is in a fixed order.

    A square root of h modulo r takes a square root of h at each root of r. Each choice of
    signs gives a complex polynomial S with S^2 = h modulo r, and U is S times a square
    root of gamma. So S is real for a positive gamma and imaginary for a negative one, and
    the square of a coefficient of S is a fraction whose square class is that of gamma.
    Where h vanishes at a root of r so does S: S = g*V for the gcd g of r and h, and V is
    read at the other roots.

    Nothing here may depend on the floating point of the machine, or two machines would
    find different pairs for one curve. The gcd is exact, the roots are taken to DIGITS
    digits, a number is rounded to a fraction only when it lies within NEAR of one, and
    exact division checks each U."""
    r, h = trim(list(r)), trim(list(h))
    if len(r) < 3 or not h or len(pgcd(r, deriv(r))) != 1:
        return []
    g = pgcd(r, h)
    rest = divmod_(r, g)[0] if len(g) > 1 else r
    if len(rest) < 2:
        return []
    try:
        with localcontext() as context:
            context.prec = DIGITS
            read = _read(rest, g, h, gammas)
    except ArithmeticError:
        # A freak of the arithmetic, such as a division by zero among the float roots, must
        # not stop a batch of claims. Nothing is read then.
        return []
    return [(gamma, list(U)) for gamma, U in sorted(read, key=lambda key: (abs(key[0]), key[0] < 0, key[1]))
            if not divmod_(add(mul(list(U), list(U)), scale(h, gamma), -1), r)[1]]


def _scale(den):
    """The least w with den dividing w^2."""
    w, f = 1, 2
    while den > 1:
        e = 0
        while den % f == 0:
            den, e = den // f, e + 1
        w *= f ** ((e + 1) // 2)
        f += 1
    return w


def cofactor(F, abc, cand, W):
    """The rational T with H*T = W on the curve, or None. On the curve 1/H = T0/r, so
    T = W*T0/r modulo F when r divides every coefficient."""
    r, T0 = norm(abc, cand), cofactor_T0(abc, cand)
    cs = []
    for c in as_y(reduce_y(b_mul(W, T0), F)[1]):
        q, rem = divmod_(c, r)
        if rem:
            return None
        cs.append(q)
    return from_y(cs)


def identities(F, abc, cand, other, gammas=None):
    """Each c, U, V, T and k with P*T = U^2 + c*Q*V^2 + k*F in integers, for P = cand and
    Q = other, both linear in y. V is a constant. `gammas` may name the constants of the
    square root that are left to try.

    Where P = 0, alpha_P*Q is the polynomial h = alpha_P*beta_Q - alpha_Q*beta_P in x, so
    the identity asks for U^2 = -c*V^2*h/alpha_P modulo the norm of P."""
    alpha, beta = cand
    h = add(scale(other[1], alpha), scale(beta, other[0]), -1)
    Q = as_H(other)
    out = []
    for gamma, U in square_roots(norm(abc, cand), h, gammas):
        c = square_class(Fraction(-gamma * alpha))
        if c is None:
            continue
        v = isqrt(-gamma * alpha // c)
        W = b_add(b_x(mul(U, U)), {key: c * v * v * co for key, co in Q.items()})
        T = cofactor(F, abc, cand, W)
        if T is None:
            continue
        w = lcm(*(Fraction(u).denominator for u in U))
        w *= _scale(lcm(*(Fraction(co * w * w).denominator for co in T.values())))
        Uw, Vw = [int(u * w) for u in U], v * w
        Tw = {key: int(co * w * w) for key, co in T.items()}
        Ww = b_add(b_x(mul(Uw, Uw)), {key: c * Vw * Vw * co for key, co in Q.items()})
        k, rem = reduce_y(b_add(b_mul(as_H(cand), Tw), Ww, -1), F)
        if not rem:
            out.append(dict(c=c, U=Uw, V=[Vw], T=Tw, k=k))
    return out


# Signs, constants and the symbols of one pair.
def empty_fibre(F, x0, limit=200):
    """A prime modulo which F(x0, y) has no root, so no integer point lies over x0."""
    for p in range(2, limit):
        if all(p % q for q in range(2, isqrt(p) + 1)) and all(value(F, x0, y, p) for y in range(p)):
            return p
    return None


def sign(F, abc, cand, reach=64, window=40):
    """H > 0 at integer points, or None.

    On the curve H*T0 = r, and 4*alpha^2*T0 = (2*alpha^2*y + t1)^2 + G(x). Beyond two cuts
    G >= 0 and r > 0, by their coefficients in the distance from the cut. Each x between
    the cuts has G >= 0 and r > 0, or a prime modulo which no point lies over it."""
    a, b, _ = abc
    alpha, beta = cand
    r = norm(abc, cand)
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    if len(r) % 2 == 0 or r[-1] <= 0 or (len(G) > 1 and (len(G) % 2 == 0 or G[-1] <= 0)):
        return None
    if len(G) == 1 and G[0] < 0:
        return None

    def beyond(x, s):
        cs = taylor(r, x, s)
        return cs[0] > 0 and min(cs) >= 0 and min(taylor(G, x, s), default=0) >= 0
    right = next((x for x in range(-reach, reach + 1) if beyond(x, 1)), None)
    left = next((x for x in range(reach, -reach - 1, -1) if beyond(x, -1)), None)
    if right is None or left is None or right - left - 1 > window:
        return None
    cases = []
    for x0 in range(left + 1, right):
        if peval(G, x0) >= 0 and peval(r, x0) > 0:
            cases.append([x0, 0])
        elif (p := empty_fibre(F, x0)):
            cases.append([x0, p])
        else:
            return None
    return dict(alpha=alpha, t1=t1, G=G, r=r, T0=cofactor_T0(abc, cand), left=left, right=right,
                below=[taylor(G, left, -1), taylor(r, left, -1)],
                above=[taylor(G, right), taylor(r, right)], cases=cases)


def cross(F, abc, first, second):
    """l, m, n and N > 0 with l*P1 + m*P2 + n*F = N, or None when the lines are parallel
    or meet on the curve.

    alpha2*P1 - alpha1*P2 = D(x) and P1*T0 - alpha1^3*F = r1(x), and s*D + t*r1 = N."""
    (a1, b1), (a2, b2) = first, second
    D = add(scale(b1, a2), scale(b2, a1), -1)
    r1 = norm(abc, first)
    bz = D and bezout(D, r1)
    if not bz:
        return None
    s, t, N = bz
    l = b_add({key: a2 * co for key, co in b_x(s).items()}, b_mul(b_x(t), cofactor_T0(abc, first)))
    return dict(l=l, m=b_x(scale(s, -a1)), n=b_x(scale(t, -a1 ** 3)), N=N)


def scaled(p, c):
    return {key: c * co for key, co in p.items() if c * co}


def certificate(F, abc, first, second, one=None, limit=SCAN):
    """The checked plan of the pair first, second, or None. `one` may give the identities
    of first that the caller has found already."""
    signs = [sign(F, abc, first), sign(F, abc, second)]
    if None in signs:
        return None
    cr = cross(F, abc, first, second)
    if cr is None:
        return None
    for one in (identities(F, abc, first, second) if one is None else one):
        for two in identities(F, abc, second, first):
            plan = _checked(F, first, second, one, two, cr, limit)
            if plan:
                return dict(plan, signs=signs)
    return None


def _checked(F, first, second, one, two, cr, limit):
    """Constants, primes and symbols of two identities, or None unless the symbols
    multiply to -1."""
    bz = [bezout(i['U'], i['V']) for i in (one, two)]
    if None in bz:
        return None
    c1, c2 = one['c'], two['c']
    # A = -c2*P1 and B = -c1*P2, with A*TA = R1^2 - B*C1^2 and B*TB = R2^2 - A*C2^2.
    P1, P2 = as_H(first), as_H(second)
    A, B = scaled(P1, -c2), scaled(P2, -c1)
    TA, TB = scaled(one['T'], -c2), scaled(two['T'], -c1)
    n1, n2, n = c2 * bz[0][2], c1 * bz[1][2], c1 * c2 * cr['N']
    try:
        fs = factor(abs(n1 * n2 * n), max_prime=MAX_PRIME)
    except ValueError:
        return None
    odd = sorted(set(fs) - {2})
    if any(p * p > limit for p in odd):
        return None
    inf = -1 if c1 > 0 and c2 > 0 else 1
    local, total = [], inf
    for p in [2] + odd:
        found = local_symbol(F, p, A, B, TA, TB, limit)
        if found is None:
            return None
        local.append([p, found[0], found[1]])
        total *= found[1]
    if total != -1:
        return None
    return dict(P=[P1, P2], c=[c1, c2], A=A, B=B, TA=TA, TB=TB,
                R=[scale(one['U'], c2), scale(two['U'], c1)], C=[scale(one['V'], c2), scale(two['V'], c1)],
                k=[scaled(one['k'], c2 * c2), scaled(two['k'], c1 * c1)],
                E=[bz[0][0], bz[1][0]], G=[bz[0][1], bz[1][1]], N=[n1, n2],
                l=scaled(cr['l'], -c1), m=scaled(cr['m'], -c2), n=scaled(cr['n'], -c1 * c2), cross=n,
                primes=odd, exponent=max((fs.count(p) for p in set(fs)), default=0), inf=inf, local=local)


# The search.
def seed_squares(r, top=None):
    """Each primitive U of degree below 4 and height at most top whose square modulo the
    quartic r is a polynomial of degree at most 2, with the primitive W it is a multiple of.

    With r4^3*x^k reduced modulo r for k = 4, 5, 6, the coefficient of x^3 in U^2 is linear
    in u0, so u1, u2 and u3 fix u0 when u3 is not zero. When u3 is zero, 2*r4*u1 = r3*u2
    and u0 is free. A constant W and a constant times a square are left out: every pair
    built on them is trivial."""
    top = SQUARE if top is None else top
    r0, r1, r2, r3, r4 = r
    v4 = [-r0, -r1, -r2, -r3]
    v5 = [r4 * a + v4[3] * b for a, b in zip([0] + v4[:3], v4)]
    v6 = [r4 * a + v5[3] * b for a, b in zip([0] + v5[:3], v4)]
    out = []

    def take(u0, u1, u2, u3):
        if abs(u0) + abs(u1) + abs(u2) + abs(u3) > top or gcd(u0, u1, u2, u3) != 1:
            return
        s4, s5, s6 = 2 * u1 * u3 + u2 * u2, 2 * u2 * u3, u3 * u3
        low = [u0 * u0, 2 * u0 * u1, 2 * u0 * u2 + u1 * u1]
        W = trim([r4 ** 3 * low[i] + r4 * r4 * s4 * v4[i] + r4 * s5 * v5[i] + s6 * v6[i] for i in range(3)])
        if len(W) < 2 or (len(W) == 3 and W[1] * W[1] == 4 * W[0] * W[2]):
            return
        g = gcd(*W)
        out.append(([u0, u1, u2, u3], [c // g for c in W]))
    for u3 in range(1, top + 1):
        for u2 in range(u3 - top, top - u3 + 1):
            rest = top - u3 - abs(u2)
            for u1 in range(-rest, rest + 1):
                num = (2 * r4 ** 3 * u1 * u2 + r4 * r4 * (2 * u1 * u3 + u2 * u2) * v4[3]
                       + 2 * r4 * u2 * u3 * v5[3] + u3 * u3 * v6[3])
                if num % (2 * r4 ** 3 * u3) == 0:
                    take(-num // (2 * r4 ** 3 * u3), u1, u2, u3)
    for u2 in range(1, top + 1):
        if r3 * u2 % (2 * r4) == 0:
            for u0 in range(-top, top + 1):
                take(u0, r3 * u2 // (2 * r4), u2, 0)
    return out


_SYMBOLS = {}


def _symbols(p):
    """Legendre symbols and inverses modulo p, and the classes gamma that a symbol allows."""
    if p not in _SYMBOLS:
        leg = [0] + [1 if pow(a, (p - 1) // 2, p) == 1 else -1 for a in range(1, p)]
        plus = sum(1 << i for i, g in enumerate(CLASSES) if leg[g % p] >= 0)
        minus = sum(1 << i for i, g in enumerate(CLASSES) if leg[g % p] <= 0)
        _SYMBOLS[p] = leg, [0] + [pow(a, -1, p) for a in range(1, p)], plus, minus
    return _SYMBOLS[p]


def _points(abc, p):
    """The points of the curve modulo p, each with the two derivatives of F there."""
    rows = []
    for x in range(p):
        a, b, c = (peval(q, x) % p for q in abc)
        da, db, dc = (peval(deriv(q), x) % p for q in abc)
        rows += [(x, y, ((da * y + db) * y + dc) % p, ((3 * y + 2 * a) * y + b) % p)
                 for y in range(p) if (((y + a) * y + b) * y + c) % p == 0]
    return rows


def screened(abc, points, seed, W, pairs):
    """The (lam, mu) in pairs that the screening primes leave, each with the classes g it
    leaves: those for which g times -alpha*mu*W can be a square on the member's points.

    The member lam*P + mu*W of the pencil of the seed P and W needs a constant times W to
    be a square modulo its norm. Each point of the curve modulo p is on one member, and
    where that member meets the curve simply, a p-adic root of the norm lies over it, so
    the Legendre symbol of W there fixes that of the constant. A candidate goes when no
    constant is left."""
    alpha, beta = seed
    slope = beta[1] if len(beta) > 1 else 0
    dW = [c * i for i, c in enumerate(W)][1:]
    every = (1 << len(CLASSES)) - 1
    alive = {pair: every for pair in pairs}
    for p in PRIMES:
        if not alive:
            break
        if alpha % p == 0:
            continue
        leg, inv, plus, minus = _symbols(p)
        keys = {}
        for lam, mu in alive:
            if lam % p and mu % p:
                keys.setdefault(lam * inv[mu % p] % p, []).append((lam, mu))
        if not keys:
            continue
        if p not in points:
            points[p] = _points(abc, p)
        wt = [peval(W, x) % p for x in range(p)]
        for x, y, fx, fy in points[p]:
            w = wt[x]
            v = (alpha * y + peval(beta, x)) % p
            if not w or not v or not fy:
                continue
            for lam, mu in keys.get(-w * inv[v] % p, ()):
                if (lam, mu) not in alive:
                    continue
                if (fx * lam * alpha - fy * (lam * slope + mu * peval(dW, x))) % p == 0:
                    continue
                alive[lam, mu] &= plus if leg[w] * leg[-alpha * mu % p] == 1 else minus
                if not alive[lam, mu]:
                    del alive[lam, mu]
    return {pair: [g for i, g in enumerate(CLASSES) if mask >> i & 1] for pair, mask in alive.items()}


def member(abc, seed, W, lam, mu):
    """The primitive member lam*P + mu*W of the pencil, with the sign that makes the
    leading coefficient of its norm positive, or None when the norm has odd degree."""
    alpha, beta = lam * seed[0], add(scale(seed[1], lam), scale(W, mu))
    g = gcd(alpha, *beta)
    for s in (1, -1):
        cand = (s * alpha // g, [s * c // g for c in beta])
        r = norm(abc, cand)
        if len(r) % 2 and r[-1] > 0:
            return cand
    return None


def seeds(abc):
    """The lines of the identity search whose norm is a squarefree quartic, by height, each
    with the sign that makes the leading coefficient of its norm positive."""
    for height in range(1, SEED + 1):
        for alpha, beta in _linear(height):
            seed = len(beta) < 3 and member(abc, (alpha, beta), [], 1, 0)
            if seed:
                r = norm(abc, seed)
                if len(r) == 5 and len(pgcd(r, deriv(r))) == 1:
                    yield seed, r


def search(F):
    """The plan of the first linked pair whose symbols multiply to -1, or None.

    Each seed line and each small U whose square modulo the norm of the seed has degree at
    most 2 give a W. The partners tried are the members lam*P + mu*W of the pencil that
    the screen leaves and that have an identity with the seed."""
    abc = parts(F)
    points, seen = {}, set()
    pairs = [(lam, mu) for lam in range(1, PENCIL + 1) for mu in range(-PENCIL, PENCIL + 1)
             if mu and gcd(lam, mu) == 1]
    for seed, r in seeds(abc):
        for _, W in seed_squares(r):
            for (lam, mu), classes in screened(abc, points, seed, W, pairs).items():
                partner = member(abc, seed, W, lam, mu)
                key = partner and (seed[0], tuple(seed[1]), partner[0], tuple(partner[1]))
                if not partner or key in seen:
                    continue
                seen.add(key)
                # On the partner, alpha times the seed is -alpha*mu*W over the content and
                # the sign that `member` took out.
                content = lam * seed[0] // partner[0]
                gammas = {square_class(Fraction(g * content)) for g in classes}
                one = identities(F, abc, partner, seed, gammas)
                plan = one and certificate(F, abc, partner, seed, one)
                if plan:
                    return plan
    return None


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        found = curve(poly)
        # A curve with an integer point has no proof. The check for a small one costs
        # nothing beside the search, so it comes first.
        if not found or _has_small_cubic_point(found[3]):
            continue
        if plan := search(found[3]):
            xv, yv, sigma, _ = found
            return dict(method='linked_identity', poly=poly, variables=''.join(binders.values()),
                        args=list(binders), plan=export(xv, yv, sigma, plan))


# The plan in the engine's monomial strings, and its Lean proof.
def _ints(p):
    return [_ints(c) if isinstance(c, list) else int(c) for c in p]


def export(xv, yv, sigma, plan):
    """The plan in the engine's monomial strings, ready for JSON. The multipliers of the
    curve become multipliers of the equation as the claim states it."""
    def eng(p, s=1):
        out = {}
        for (i, j), c in p.items():
            term = ''.join(sorted(xv * i + yv * j))
            out[term] = out.get(term, 0) + s * int(c)
        return {t: c for t, c in out.items() if c}
    signs = [dict(alpha=s['alpha'], k=sigma * s['alpha'] ** 3, t1=_ints(s['t1']), G=_ints(s['G']),
                  r=_ints(s['r']), T0=eng(s['T0']), left=s['left'], right=s['right'],
                  below=_ints(s['below']), above=_ints(s['above']), cases=_ints(s['cases']))
             for s in plan['signs']]
    return dict(x=xv, y=yv, c=plan['c'], P=[eng(p) for p in plan['P']], signs=signs,
                A=eng(plan['A']), B=eng(plan['B']), TA=eng(plan['TA']), TB=eng(plan['TB']),
                R=_ints(plan['R']), C=_ints(plan['C']), k=[eng(k, sigma) for k in plan['k']],
                E=_ints(plan['E']), G=_ints(plan['G']), N=plan['N'],
                l=eng(plan['l']), m=eng(plan['m']), n=eng(plan['n'], sigma), cross=plan['cross'],
                primes=plan['primes'], exponent=plan['exponent'], inf=plan['inf'], local=plan['local'])


def _positive(i, P, s, xv, yv, fP, text, expr):
    """0 < P at integer points: P*T0 = r on the curve, with 0 <= T0 where G >= 0."""
    G, r = text(s['G']), text(s['r'])
    alts = [f'{xv} ≤ {s["left"]}', f'{s["right"]} ≤ {xv}'] + [f'{xv} = {x0}' for x0, _ in s['cases']]
    out = [f'have norm{i} : {P} * {expr(s["T0"])} = {r} := by',
           f'  linear_combination ({s["k"]}) * eq',
           f'have reg{i} : 0 ≤ {G} ∧ 0 < {r} := by',
           f'  rcases (show {" ∨ ".join(alts)} by omega) with ' + ' | '.join('h' for _ in alts)]
    for cut, op, (cg, cr), gap in ((s['left'], '-', s['below'], f'({s["left"]}) - {xv}'),
                                   (s['right'], '+', s['above'], f'{xv} - ({s["right"]})')):
        out += [f'  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {xv} = ({cut}) {op} u :=',
                f'      ⟨{gap}, by omega, by omega⟩',
                f'    have e1 : 0 ≤ {_series(cg)} := by positivity',
                f'    have e2 : 0 < {_series(cr)} := by positivity',
                '    exact ⟨e1.trans_eq (by ring), e2.trans_eq (by ring)⟩']
    for x0, p in s['cases']:
        out.append(f'  · exact ({QI}.off_fibre {p} {fP} ({x0}) {xv} {yv} (by decide) (by decide +kernel)'
                   ' h eq).elim' if p else '  · rw [h]; norm_num')
    return out + [f'have hT{i} : 0 ≤ {expr(s["T0"])} := by',
                  f'  linarith only [sq_nonneg (2*{s["alpha"] ** 2}*{yv} + ({text(s["t1"])})), reg{i}.1]',
                  f'have pos{i} : 0 < {P} := {QI}.right_pos norm{i} reg{i}.2 hT{i}']


def emit(poly, variables, plan):
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    xv, yv = plan['x'], plan['y']
    order = xv + yv
    expr = lambda p: dilation.expression(p, order, {v: v for v in order}) if p else '(0:ℤ)'
    form = lambda p: dilation.expression(p, order) if p else '(.lit 0)'
    uni = lambda p: {xv * i: c for i, c in enumerate(p) if c}
    text = lambda p: jump.expr(uni(p)) if any(p) else '0'
    fP = form(poly)
    A, B, TA, TB = (expr(plan[key]) for key in ('A', 'B', 'TA', 'TB'))
    forms = ' '.join(form(plan[key]) for key in ('A', 'B', 'TA', 'TB'))
    L = [f'intro {" ".join(variables)} eq']
    for i, (P, s) in enumerate(zip(plan['P'], plan['signs']), 1):
        L += _positive(i, expr(P), s, xv, yv, fP, text, expr)
    # A = -c2*P1 and B = -c1*P2 take their signs from the constants.
    c1, c2 = plan['c']
    for name, X, c, pos in (('A', A, c2, 'pos1'), ('B', B, c1, 'pos2')):
        L.append(f'have s{name} : {X} < 0 := by linarith only [{pos}]' if c > 0
                 else f'have s{name} : 0 < {X} := by linarith only [{pos}]')
        L.append(f'have h{name} : {X} ≠ 0 := s{name}.ne' + ('' if c > 0 else "'"))
    R, C = [expr(uni(p)) for p in plan['R']], [expr(uni(p)) for p in plan['C']]
    for i, (X, T, Y) in enumerate(((A, TA, B), (B, TB, A))):
        L += [f'have iden{i + 1} : {X} * {T} = {R[i]} ^ 2 - {Y} * {C[i]} ^ 2 := by',
              f'  linear_combination ({jump.expr(plan["k"][i])}) * eq',
              f'have bez{i + 1} : {expr(uni(plan["E"][i]))} * {R[i]} + {expr(uni(plan["G"][i]))} * {C[i]}'
              f' = ({plan["N"][i]} : ℤ) := by ring']
    L += [f'have cross : {expr(plan["l"])} * {A} + {expr(plan["m"])} * {B} = ({plan["cross"]} : ℤ) := by',
          f'  linear_combination ({jump.expr(plan["n"])}) * eq',
          f'have key := {NS}.pair {lst(plan["primes"])} {plan["exponent"]} (by norm_num) (by decide)',
          '  (by decide) hA hB iden1 iden2 bez1 bez2 cross (by norm_num)']
    scan = '  (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq hA hB iden1 iden2'
    names = ['sInf']
    for p, e, eps in plan['local']:
        names.append(f's{p}')
        if p == 2:
            L += [f'have s2 : {HS}.twoSym {A} {B} = {eps} := {NS}.two_symbol {e} {2 ** e} ({eps})',
                  f'  {fP} {forms} [{xv}, {yv}] (by norm_num) (by norm_num)', scan]
        else:
            L += [f'have s{p} : {HS}.oddSym {p} {A} {B} = {eps} := {NS}.odd_symbol {p} {e} {p ** e} ({eps})',
                  f'  {fP} {forms} [{xv}, {yv}] ' + ' '.join(['(by norm_num)'] * 5), scan]
    if plan['inf'] == -1:
        L.append(f'have sInf : {HS}.realSym {A} {B} = -1 := {HS}.realSym_neg sA sB')
    elif c2 < 0:
        L.append(f'have sInf : {HS}.realSym {A} {B} = 1 := {HS}.realSym_nonneg_left sA.le _')
    else:
        L.append(f'have sInf : {HS}.realSym {A} {B} = 1 := {HS}.realSym_nonneg_right _ sB.le')
    lemmas = 'List.map_nil, List.prod_nil' + (', List.map_cons, List.prod_cons' if plan['primes'] else '')
    return prop, '\n'.join(L + [
        f'simp only [{lemmas}] at key',
        f'rw [{", ".join(names)}] at key',
        'exact absurd key (by norm_num)'])
