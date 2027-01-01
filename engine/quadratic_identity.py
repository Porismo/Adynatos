"""Quadratic identities H*T = U^2 + d*V^2 on cubic curves in y.

Grechuk and Go (arXiv:2610.18916, Section 2) settle curves
y^3 + a(x)*y^2 + b(x)*y + c(x) = 0 with an identity H*T = U^2 + d*V^2 that holds on
the curve, where U and V depend on x alone. If the Jacobi symbol of -d at H, with the
primes of 2d removed, is -1 at every integer point, some prime p with symbol -1 divides
H, T, U and V. A Bezout identity E*U + G*V = N leaves finitely many p, and a sweep modulo
each one finds no common zero.

The search enumerates H = q*y + R(x) and positive semidefinite H = q*y^2 + B(x)*y + C(x)
by height, the linear ones alone after the first 150,000 candidates and up to height 32.
For each H it computes the norm r(x) of H on the curve, keeps the squarefree
d built from the primes up to 13 for which no simple root of r modulo a small prime is
inert, reads the residue classes of H at the primes of 2d, and only then solves
kappa*r = U^2 + d*V^2 exactly.

For d > 0, H must be positive. When completing the square in T leaves a remainder that is
negative for some x, the proof cuts x on both sides and shows that the curve has no point
over each x between the cuts. An identity whose classes give the symbol -1 at only part of
the solutions modulo a power of one prime settles that part, and two whose parts cover
every solution settle the curve.
"""
from collections import OrderedDict
from itertools import combinations, product
from math import gcd, isqrt, prod
from operator import mul as mul_

import jump
from curve_forms import (
    RHO_STEPS,
    add,
    as_H,
    as_y,
    b_add,
    b_mul,
    b_x,
    bezout,
    cofactor_T0,
    compile_mod,
    crt,
    cubic_curve,
    curve,
    deriv,
    discriminant,
    divmod_,
    eval_compiled,
    ext_gcd,
    factor,
    from_y,
    integral_form,
    is_prime,
    monic,
    mul,
    norm,
    norm_forms,
    odd_primes,
    parts,
    peval,
    pgcd,
    quad_curve,
    rational,
    reduce_y,
    roots,
    scale,
    search_key,
    square_class,
    squarefree,
    taylor,
    trim,
    valuation,
    value,
)
from quadratic_divisor import negative_symbol
from quadratic_identity_emit import MEM, NS, emit, lst

BUDGET = 441992      # candidates H tried per curve
BUDGET_DEG3 = 4000   # fast budget for degree-3 cubics
BUDGET_QUAD = 12000  # fast budget for quadratic-in-y curves
BOTH = 150000        # the first of them, by height, are linear and quadratic
REACH = 32           # the rest are the linear H that follow, up to this height
LIMIT_P = 5000       # largest prime swept in Lean
MAX_PRIME = 10 ** 12  # largest prime factor accepted for Lean norm_num checks
UNITS = (2, 3, 5, 7, 11, 13)
SCREEN = [p for p in range(3, 400) if all(p % q for q in range(2, isqrt(p) + 1))]
SOLUTIONS_CACHE = 512

# Residue classes of H at the primes of 2d.
_SOLUTIONS = OrderedDict()


class Given(dict):
    """A curve with the residue classes that its solutions of interest lie in.

    `classes(m)` lists the pairs (x, y) modulo m to read in place of every solution of the
    curve modulo m. A reduction states it: the image of a scaling holds the solutions of
    the equation it came from on a sublattice, and the image can have classes that none of
    them reaches."""
    classes = None


def _prime_power_base(m):
    """If `m = l^e` with `e >= 2` for a prime `l`, return `l`, else None."""
    if m < 4:
        return None
    for l in (2, 3, 5, 7, 11, 13):
        if m % l == 0:
            t = m
            while t % l == 0:
                t //= l
            return l if t == 1 else None
    return None


def solutions(F, m):
    if isinstance(F, Given):
        return F.classes(m)
    key = (frozenset(F.items()), m)
    cached = _SOLUTIONS.get(key)
    if cached is not None:
        _SOLUTIONS.move_to_end(key)
        return cached
    terms = compile_mod(F, m)
    l = _prime_power_base(m)
    if l is not None:
        prev_m = m // l
        prev_rows = solutions(F, prev_m)
        rows = sorted(
            (x0 + a * prev_m, y0 + b * prev_m)
            for x0, y0 in prev_rows
            for a in range(l)
            for b in range(l)
            if eval_compiled(terms, x0 + a * prev_m, y0 + b * prev_m, m) == 0
        )
    else:
        rows = [(x, y) for x in range(m) for y in range(m) if eval_compiled(terms, x, y, m) == 0]
    _SOLUTIONS[key] = rows
    if len(_SOLUTIONS) > SOLUTIONS_CACHE:
        _SOLUTIONS.popitem(last=False)
    return rows


def levels(F, H, l, c, bound, level_cache=None):
    """Every level l^e <= bound at which the classes fix v_l(H) and H/l^v modulo l^c."""
    if level_cache is not None:
        ckey = (l, c, bound)
        if ckey in level_cache:
            return level_cache[ckey]
    out = []
    e = c
    lc = l ** c
    while l ** e <= bound:
        m = l ** e
        h_mod = compile_mod(H, m)
        rs = sorted({eval_compiled(h_mod, x, y, m) for x, y in solutions(F, m)})
        if not rs:
            if level_cache is not None:
                level_cache[(l, c, bound)] = None
            return None
        if all(r and valuation(r, l) + c <= e for r in rs):
            groups = sorted({(valuation(r, l), (r // l ** valuation(r, l)) % lc) for r in rs})
            out.append(dict(l=l, c=c, m=m, rs=rs, groups=[list(g) for g in groups]))
        e += 1
    if level_cache is not None:
        level_cache[(l, c, bound)] = out
    return out


def _primes(d):
    """The primes read, the modulus of the symbol and whether 2 splits, for this d."""
    split = (-d) % 8 == 1
    primes = odd_primes(d) if split else [2] + odd_primes(d)
    cs = [1 if l != 2 else (3 if d % 2 == 0 else 2) for l in primes]
    return primes, cs, (abs(d) if split else 4 * abs(d)), split


def _combo(d, k, split, locs, pick):
    """The stripped factor s and the residues of H/s modulo k for one group at each prime,
    when they fix the symbol -1."""
    s = prod(loc['l'] ** v for loc, (v, _) in zip(locs, pick))
    parts_ = []
    for loc, (v, u) in zip(locs, pick):
        mod = loc['l'] ** loc['c']
        parts_.append(((u * pow(s // loc['l'] ** v, -1, mod)) % mod, mod))
    r0 = crt(parts_) if parts_ else 0
    rs = [r0 % k] if d > 0 else sorted({r0 % k, (-r0) % k})
    if split:
        good = all(gcd(r, k) == 1 and negative_symbol(r, k) for r in rs)
    else:
        good = all(gcd(r, k) == 1 and negative_symbol(-d, r) for r in rs)
    return dict(pick=[list(g) for g in pick], s=s, rs=rs) if good else None


def residue_plan(F, H, d, bound2=64, bound_odd=81, deepest=False, level_cache=None):
    """Classes of H at the primes of 2d that fix J(-d | H with those primes removed) = -1.

    When -d = 1 mod 8 the prime 2 splits, J(-d | n) depends on n mod |d| alone for every
    n > 0 and only the odd primes of d are read."""
    primes, cs, k, split = _primes(d)
    options = []
    for l, c in zip(primes, cs):
        found = levels(F, H, l, c, bound2 if l == 2 else bound_odd, level_cache)
        if not found:
            return None
        options.append(found[-1:] if deepest else found)
    best = None
    for locs in product(*options):
        cost = sum(loc['m'] ** 2 for loc in locs)
        if best is not None and cost >= best[0]:
            continue
        combos = []
        for pick in product(*[loc['groups'] for loc in locs]):
            combo = _combo(d, k, split, locs, pick)
            if combo is None:
                break
            combos.append(combo)
        else:
            best = (cost, dict(k=k, split=split, locs=list(locs), combos=combos))
    return best[1] if best else None


def top_level(l, bound2=64, bound_odd=81):
    m, bound = l, (bound2 if l == 2 else bound_odd)
    while m * l <= bound:
        m *= l
    return m


def point_groups(F, H, l, c, m, pts_cache=None):
    """H modulo m at each solution of F modulo m, with its group where m fixes it."""
    if pts_cache is not None:
        ckey = (l, c, m)
        if ckey in pts_cache:
            return pts_cache[ckey]
    e = 0
    while l ** e < m:
        e += 1
    lc = l ** c
    h_mod = compile_mod(H, m)
    out = []
    for x, y in solutions(F, m):
        r = eval_compiled(h_mod, x, y, m)
        v = valuation(r, l) if r else e
        out.append((r, (v, (r // l ** v) % lc) if v + c <= e else None))
    if pts_cache is not None:
        pts_cache[(l, c, m)] = out
    return out


def partial_plans(F, H, d, bound2=64, bound_odd=81, level_cache=None, pts_cache=None):
    """Plans that fix the symbol -1 on part of the solutions modulo one prime power.

    At each prime l of 2d in turn the other primes must fix their groups at every
    solution. A group of H at l is kept when every choice of groups at the other primes
    gives the symbol -1, and the plan covers the solutions modulo the largest power of l
    within the bound whose group is kept."""
    primes, cs, k, split = _primes(d)
    options = [levels(F, H, l, c, bound2 if l == 2 else bound_odd, level_cache) or []
               for l, c in zip(primes, cs)]
    deep = [found[-1] if found else None for found in options]
    out = []
    for i, (l, c) in enumerate(zip(primes, cs)):
        if any(loc is None for j, loc in enumerate(deep) if j != i):
            continue
        m = top_level(l, bound2, bound_odd)
        pts = point_groups(F, H, l, c, m, pts_cache)
        good = []
        for g in sorted({g for _, g in pts if g}):
            locs = [dict(l=l, c=c, groups=[list(g)]) if j == i else loc for j, loc in enumerate(deep)]
            if all(_combo(d, k, split, locs, pick) for pick in product(*[loc['groups'] for loc in locs])):
                good.append(g)
        keep = set(good)
        bits = sum(1 << n for n, (_, g) in enumerate(pts) if g in keep)
        if bits and bits != (1 << len(pts)) - 1:
            out.append(dict(d=d, i=i, l=l, c=c, m=m, n=len(pts), bits=bits, good=good, deep=deep,
                            options=options, k=k, split=split))
    return out


def branch_plan(part, m, rs, groups):
    """The residue plan of one side of a pair: the kept classes modulo m at l, and at each
    other prime the cheapest level at which every choice still gives the symbol -1."""
    def good(locs):
        return all(_combo(part['d'], part['k'], part['split'], locs, pick)
                   for pick in product(*[loc['groups'] for loc in locs]))
    locs = list(part['deep'])
    locs[part['i']] = dict(l=part['l'], c=part['c'], m=m, rs=rs, groups=groups)
    for j, found in enumerate(part['options']):
        if j != part['i']:
            locs[j] = next(loc for loc in found if good(locs[:j] + [loc] + locs[j + 1:]))
    combos = [_combo(part['d'], part['k'], part['split'], locs, pick)
              for pick in product(*[loc['groups'] for loc in locs])]
    return dict(k=part['k'], split=part['split'], locs=locs, combos=combos, given=part['l'])


# Signs, Bezout and the finishing sweep.
def positivity(H):
    """H >= 0 everywhere: 4q*H = (2q*y + B)^2 + D(x) with D semidefinite."""
    hs = as_y(H)
    if len(hs) != 3 or len(hs[2]) != 1 or hs[2][0] <= 0:
        return None
    q, B, C = hs[2][0], hs[1], hs[0]
    D = add(scale(C, 4 * q), mul(B, B), -1)
    if (len(D) == 1 and D[0] >= 0) or (len(D) == 3 and D[2] > 0 and D[1] ** 2 <= 4 * D[2] * D[0]):
        return dict(kind='quadratic', q=q, B=B, D=D)
    return None


def linear_sign(abc, cand, kappa):
    """kappa*T0 >= 0 at integer points: 4*alpha^2*T0 = (2*alpha^2*y + t1)^2 + G(x)."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    if not G or (len(G) == 1 and G[0] >= 0):
        return dict(kind='linear', alpha=alpha, t1=t1, G=G, k=None)
    if len(G) != 3 or G[2] <= 0:
        return None
    k = (-G[1]) // (2 * G[2])
    if peval(G, k) < 0 or peval(G, k + 1) < 0:
        return None
    return dict(kind='linear', alpha=alpha, t1=t1, G=G, k=k)


def empty_fibre(F, x0, limit=200):
    """A prime modulo which F(x0, y) has no root, so no integer point lies over x0."""
    for p in range(2, limit):
        if is_prime(p) and all(value(F, x0, y, p) for y in range(p)):
            return p
    return None


def curve_sign(F, abc, cand, kappa, reach=64, window=40):
    """kappa*T0 >= 0 at integer points, through the curve where G is negative.

    With 4*alpha^2*T0 = (2*alpha^2*y + t1)^2 + G(x), the coefficients of G(x1 + t) and of
    G(x2 - t) are nonnegative, so G >= 0 for x >= x1 and for x <= x2. Every x strictly
    between them has a prime modulo which the curve has no point over x."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    if len(G) < 2 or len(G) % 2 == 0 or G[-1] <= 0:
        return None
    right = next((x for x in range(-reach, reach + 1) if min(taylor(G, x)) >= 0), None)
    left = next((x for x in range(reach, -reach - 1, -1) if min(taylor(G, x, -1)) >= 0), None)
    if right is None or left is None or right - left - 1 > window:
        return None
    fibres = []
    for x0 in range(left + 1, right):
        p = empty_fibre(F, x0)
        if p is None:
            return None
        fibres.append([x0, p])
    return dict(kind='fibres', alpha=alpha, t1=t1, G=G, left=left, right=right,
                below=taylor(G, left, -1), above=taylor(G, right), fibres=fibres)


def disc_sign(F, abc, cand, kappa, reach=64, window=40):
    """kappa*T0 >= 0 at integer points, through the discriminant where G is negative.

    The cofactor also satisfies 4*T0 = (alpha*y + s(x))^2 + alpha^2*W with s = alpha*a - 2*beta
    and W = 3y^2 + 2ay + 4b - a^2. At a root y of the cubic, W = -(y2 - y3)^2 for its other two
    roots, and on the curve F_y^2*W = -D(x), where D is the discriminant in y. So W >= 0
    wherever D < 0. -D has a positive leading coefficient, and beyond two cuts its coefficients
    in the distance from the cut are nonnegative with a positive constant. Each x between the
    cuts has G >= 0, D < 0 or no integer point over it."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    nD = scale(discriminant(abc), -1)
    if len(nD) < 2 or len(nD) % 2 == 0 or nD[-1] <= 0:
        return None
    ok = lambda cs: cs[0] > 0 and min(cs) >= 0
    right = next((x for x in range(-reach, reach + 1) if ok(taylor(nD, x))), None)
    left = next((x for x in range(reach, -reach - 1, -1) if ok(taylor(nD, x, -1))), None)
    if right is None or left is None or right - left - 1 > window:
        return None
    cases = []
    for x0 in range(left + 1, right):
        if peval(nD, x0) > 0:
            cases.append([x0, 'D'])
        elif peval(G, x0) >= 0:
            cases.append([x0, 'G'])
        elif (p := empty_fibre(F, x0)):
            cases.append([x0, p])
        else:
            return None
    Fy = from_y([b, scale(a, 2), [3]])
    W = from_y([add(scale(b, 4), mul(a, a), -1), scale(a, 2), [3]])
    K, rem = reduce_y(b_add(b_mul(b_mul(Fy, Fy), W), b_x(nD), -1), F)
    if rem:
        return None
    return dict(kind='disc', alpha=alpha, t1=t1, G=G, s=add(scale(a, alpha), scale(beta, -2)), D=nD,
                Fy=Fy, W=W, K=K, left=left, right=right, below=taylor(nD, left, -1),
                above=taylor(nD, right), cases=cases)


def common_zero(F, H, T, U, V, p):
    for x in range(p):
        if peval(U, x) % p or peval(V, x) % p:
            continue
        for y in range(p):
            if value(F, x, y, p) == 0 and value(H, x, y, p) == 0 and value(T, x, y, p) == 0:
                return x, y
    return None


def _checked(F, abc, cand, H, T0, kappa, d, U, V):
    """The identity, the sign of H, the Bezout identity and the swept primes, or None."""
    T = {key: kappa * c for key, c in T0.items()}
    k, rem = reduce_y(b_add(b_mul(H, T), b_add(b_x(mul(U, U)), b_x(scale(mul(V, V), d))), -1), F)
    if rem:
        return None
    sign = None
    if d > 0:
        if len(cand) == 3:
            sign = positivity(H)
        else:
            sign = (linear_sign(abc, cand, kappa) or curve_sign(F, abc, cand, kappa)
                    or disc_sign(F, abc, cand, kappa))
        if sign is None:
            return None
    bz = bezout(U, V)
    if bz is None:
        return None
    E, G, N = bz
    try:
        fs = factor(N, max_prime=MAX_PRIME)
    except ValueError:
        return None
    primes = sorted(set(fs))
    bad = [p for p in primes if p > 2 and negative_symbol(-d, p)]
    if any(p > LIMIT_P for p in bad) or any(common_zero(F, H, T, U, V, p) for p in bad):
        return None
    return dict(H=H, T=T, k=k, U=U, V=V, d=d, kappa=kappa, E=E, G=G, N=N, primes=primes,
                exponent=max((fs.count(p) for p in primes), default=0), bad=bad, sign=sign)


def certificate(F, abc, cand, ds, partials=None):
    """A checked plan for the candidate H and one of the d in ds, or None.

    Given a list, partials gains each checked identity whose residue classes settle only
    part of the solutions, once for each d."""
    H = as_H(cand)
    # Law 6: share per-H residue levels and point groups across all surviving d in ds.
    level_cache = {}
    pts_cache = {}
    full = {d for d in ds if residue_plan(F, H, d, deepest=True, level_cache=level_cache)}
    part = {}
    if partials is not None:
        for d in ds:
            if d not in full and (found := partial_plans(F, H, d, level_cache=level_cache, pts_cache=pts_cache)):
                part[d] = found
    if not full and not part:
        return None
    r, T0 = norm(abc, cand), cofactor_T0(abc, cand)
    for kappa, d, U, V in norm_forms(r):
        if d not in full and d not in part:
            continue
        base = _checked(F, abc, cand, H, T0, kappa, d, U, V)
        if base is None:
            continue
        if d in full:
            plan = residue_plan(F, H, d, level_cache=level_cache)
            if plan is not None:
                return dict(base, residues=plan)
        else:
            partials.extend(dict(base, partial=p) for p in part.pop(d))
    return None


# The screen: for p inert in Q(sqrt(-d)), kappa*r = U^2 + d*V^2 has no simple root mod p.
class Table:
    def __init__(self, units=UNITS, primes=SCREEN):
        mags = sorted(prod(c) for k in range(len(units) + 1) for c in combinations(units, k))
        self.ds = [s * n for n in mags for s in (1, -1) if s * n != -1]
        self.primes = primes
        self.inert = {p: sum(1 << i for i, d in enumerate(self.ds) if pow(-d % p, (p - 1) // 2, p) == p - 1)
                      for p in primes}
        self.all = (1 << len(self.ds)) - 1

    def members(self, mask):
        return [d for i, d in enumerate(self.ds) if mask >> i & 1]


_TABLE = []


def table():
    if not _TABLE:
        _TABLE.append(Table())
    return _TABLE[0]


_POWERS = [[x ** k for k in range(13)] for x in range(SCREEN[-1] + 1)]


def allowed(r, tab):
    """The d for which no prime with a simple root of r is inert.

    Keeps C-level `sum(map(mul_, r, _POWERS[x]))` with cross-prime cached `vals`,
    skips primes whose inert mask cannot prune any surviving d, and checks bounded
    16-element product chunks instead of accumulating a 34k-bit global product.
    """
    n = len(r) - 1
    if n < 2 or n % 2:
        return 0
    if n >= len(_POWERS[0]):
        for x, row in enumerate(_POWERS):
            row.extend(x ** k for k in range(len(row), n + 1))
    g = 0
    for c in r:
        g = gcd(g, c)
    mask, vals, chunks, dr = tab.all, [], [], None
    chunk_prod = 1
    chunk_start = 0
    for p in tab.primes:
        inert_p = tab.inert[p]
        if not (mask & inert_p) or g % p == 0:
            continue
        if len(vals) < p:
            old_len = len(vals)
            new = [sum(map(mul_, r, _POWERS[x])) for x in range(old_len, p)]
            vals += new
            for idx, v in enumerate(new, start=old_len):
                chunk_prod *= v
                if idx - chunk_start == 15:
                    chunks.append((chunk_start, idx + 1, chunk_prod))
                    chunk_prod = 1
                    chunk_start = idx + 1
        # Check complete chunks covering [0, p) and any trailing tail.
        found_simple = False
        for lo, hi, cp in chunks:
            if lo >= p:
                break
            if cp % p == 0:
                end = hi if hi < p else p
                for x0 in range(lo, end):
                    if vals[x0] % p == 0:
                        dr = dr or deriv(r)
                        if sum(map(mul_, dr, _POWERS[x0])) % p:
                            found_simple = True
                            break
                if found_simple:
                    break
        if not found_simple and chunk_start < p and chunk_prod % p == 0:
            for x0 in range(chunk_start, p):
                if vals[x0] % p == 0:
                    dr = dr or deriv(r)
                    if sum(map(mul_, dr, _POWERS[x0])) % p:
                        found_simple = True
                        break
        if found_simple:
            mask &= ~inert_p
            if not mask:
                return 0
    return mask


def _signed(n):
    return (n, -n) if n else (0,)


def _linear(h):
    """The primitive H = alpha*y + beta(x) of height h."""
    for alpha in range(1, h + 1):
        rest = h - alpha
        for b2 in range(-rest, rest + 1):
            r2 = rest - abs(b2)
            for b1 in range(-r2, r2 + 1):
                for b0 in _signed(r2 - abs(b1)):
                    if gcd(gcd(gcd(alpha, b0), b1), b2) == 1:
                        yield alpha, trim([b0, b1, b2])


def _quadratic(h):
    """The primitive semidefinite H = q*y^2 + B(x)*y + C(x) of height h."""
    for q in range(1, h + 1):
        for c2 in range(1, h - q + 1):
            rest = h - q - c2
            for b1 in range(-rest, rest + 1):
                a2 = 4 * q * c2 - b1 * b1
                if a2 <= 0:
                    continue
                r1 = rest - abs(b1)
                for b0 in range(-r1, r1 + 1):
                    r0 = r1 - abs(b0)
                    for c1 in range(-r0, r0 + 1):
                        a1 = 4 * q * c1 - 2 * b1 * b0
                        for c0 in _signed(r0 - abs(c1)):
                            a0 = 4 * q * c0 - b0 * b0
                            if a0 < 0 or a1 * a1 > 4 * a2 * a0:
                                continue
                            if gcd(gcd(gcd(gcd(gcd(q, b0), b1), c2), c1), c0) == 1:
                                yield q, trim([b0, b1]), trim([c0, c1, c2])


def candidates(top=40):
    """Linear and semidefinite quadratic H, primitive, by height."""
    for h in range(1, top + 1):
        yield from _linear(h)
        yield from _quadratic(h)


def lineup(top=40):
    """The candidates in the order the search tries them: the first BOTH as `candidates`
    gives them, then the linear H alone among those that follow, up to height REACH.

    The quadratic H of a height outnumber the linear ones several times over, so the linear
    H reach much further for the same work."""
    count = 0
    for h in range(1, top + 1):
        for cand in _linear(h):
            if count >= BOTH and h > REACH:
                return
            yield cand
            count += 1
        for cand in _quadratic(h):
            if count >= BOTH:
                break
            yield cand
            count += 1


def _has_small_cubic_point(F, radius=12):
    """Fast `< 0.1 ms` small-box integer-root screen for `y^3 + a(x)*y^2 + b(x)*y + c(x) = 0`.

    Only called on plain curve dicts (never on `Given` sublattice wrappers, where off-lattice
    points of the image curve may exist). Eliminates multi-minute searches on solvable controls.
    """
    a, b, c = parts(F)
    for x in range(-radius, radius + 1):
        ax, bx, cx = peval(a, x), peval(b, x), peval(c, x)
        if cx == 0:
            return True
        if ax == 0 and bx == 0:
            t = abs(cx)
            r = round(t ** (1 / 3))
            for cand in (r - 1, r, r + 1):
                if cand > 0 and cand * cand * cand == t:
                    return True
            continue
        for y in range(-12, 13):
            if y and cx % y == 0 and ((y + ax) * y + bx) * y + cx == 0:
                return True
        ac = abs(cx)
        if ac <= 4096:
            lim = isqrt(ac)
            for d in range(13, lim + 1):
                if ac % d == 0:
                    for y in (d, -d, ac // d, -(ac // d)):
                        if ((y + ax) * y + bx) * y + cx == 0:
                            return True
    return False


def _has_small_quad_point(A, B, C, radius=16):
    """Fast `< 0.1 ms` small-box integer-root screen for `A*y^2 + B(x)*y + C(x) = 0`."""
    twoA = 2 * A
    for x in range(-radius, radius + 1):
        bx, cx = peval(B, x), peval(C, x)
        disc = bx * bx - 4 * A * cx
        if disc < 0:
            continue
        s = isqrt(disc)
        if s * s == disc and ((-bx + s) % twoA == 0 or (-bx - s) % twoA == 0):
            return True
    return False


def search(F, budget=None):
    """The first single identity within the budget, or else the first pair of identities
    whose residue classes modulo one prime power together cover every solution. Past the
    first BOTH candidates the search goes on only while it has no pair."""
    if not isinstance(F, Given) and _has_small_cubic_point(F):
        return None
    n_deg = max((i for i, _ in F), default=0)
    budget = (BUDGET_DEG3 if n_deg == 3 else BUDGET) if budget is None else budget
    abc = parts(F)
    tab = table()
    seen, pair = {}, None
    for tried, cand in enumerate(lineup()):
        if tried >= budget or (pair and tried >= BOTH):
            break
        mask = allowed(norm(abc, cand), tab)
        if not mask:
            continue
        new = None if pair else []
        plan = certificate(F, abc, cand, tab.members(mask), new)
        if plan:
            plan['tried'] = tried + 1
            return plan
        for b in new or []:
            part = b['partial']
            kept = seen.setdefault(part['l'], {})
            every = (1 << part['n']) - 1
            a = next((a for bits, a in kept.items() if bits | part['bits'] == every), None)
            if a:
                pair = _pair(F, a, b, tried + 1)
                break
            kept.setdefault(part['bits'], b)
    return pair


def _pair(F, a, b, tried):
    """The pair at the smallest power of their prime at which the kept classes still cover
    every solution."""
    l, top = a['partial']['l'], a['partial']['m']
    keeps = [set(c['partial']['good']) for c in (a, b)]
    m = l ** max(a['partial']['c'], b['partial']['c'])
    while True:
        sides = [point_groups(F, c['H'], l, c['partial']['c'], m) for c in (a, b)]
        if m >= top or all(g in keeps[0] or h in keeps[1] for (_, g), (_, h) in zip(*sides)):
            break
        m *= l

    def branch(c, pts, keep):
        rs = sorted({r for r, g in pts if g in keep})
        groups = [list(g) for g in sorted({g for _, g in pts if g in keep})]
        return dict({k: v for k, v in c.items() if k != 'partial'},
                    residues=branch_plan(c['partial'], m, rs, groups))
    return dict(cover=True, l=l, m=m, tried=tried, first=branch(a, sides[0], keeps[0]),
                second=branch(b, sides[1], keeps[1]))


def _has_small_bivar_point(P, radius=12):
    """Fast `< 0.5 ms` integer-point screen on an original unscaled bivariate polynomial `P`."""
    if not P:
        return True
    cs = as_y(P)
    # Only screen if constant in y is small enough; evaluate via Horner in y for small (x, y).
    for x in range(-radius, radius + 1):
        ys = [peval(c, x) for c in cs]
        c0 = ys[0] if ys else 0
        if c0 == 0:
            return True
        for y in range(-radius, radius + 1):
            if y and c0 % y == 0:
                v = 0
                for coeff in reversed(ys):
                    v = v * y + coeff
                if v == 0:
                    return True
    return False


def pulled(poly, image, substitution, multiplier, budget=None):
    """The plan for `poly` from an identity on its image under y -> s*y, or None.

    `image` is the curve that a chain of reductions made of poly, with
    image(x, s*y) = multiplier * poly(x, y). Every solution of poly gives the solution
    (x, s*y) of the image, so the search reads only those classes modulo m. The plan is
    then written in the unknowns of poly: H, T and the multipliers are composed with
    y -> s*y, and Lean checks the residues, the identity and the sweeps on poly itself.
    The image is never stated, so it may have integer solutions off the sublattice."""
    found = curve(image)
    if not found:
        return None
    xv, yv, sigma, F = found
    if substitution.get(xv) != {xv: 1} or set(substitution.get(yv, {})) != {yv}:
        return None
    s = substitution[yv][yv]
    if abs(s) == 1:
        return None
    P = {}
    for t, c in poly.items():
        key = (t.count(xv), t.count(yv))
        P[key] = P.get(key, 0) + c
    if any(len(t) != t.count(xv) + t.count(yv) for t in poly):
        return None
    # Law 4: screen the ORIGINAL unscaled `poly` (sound: any integer zero of P proves
    # `poly = 0` is satisfiable, avoiding 441,992-candidate searches on solvable controls).
    if _has_small_bivar_point(P):
        return None
    kept = {}
    P_terms_cache = {}

    def classes(m):
        if m not in kept:
            p_mod = P_terms_cache.get(m)
            if p_mod is None:
                p_mod = compile_mod(P, m)
                P_terms_cache[m] = p_mod
            kept[m] = sorted({(x, s * y % m) for x in range(m) for y in range(m)
                              if eval_compiled(p_mod, x, y, m) == 0})
        return kept[m]

    given = Given(F)
    given.classes = classes
    plan = search(given, budget)
    return plan and pull(export(xv, yv, sigma, plan), yv, s, multiplier)


def pull(plan, yv, s, multiplier):
    """An exported plan in the unknowns before y -> s*y, where the equation of the plan at
    (x, s*y) is multiplier times the equation before."""
    if plan.get('cover'):
        return dict(plan, first=pull(plan['first'], yv, s, multiplier),
                    second=pull(plan['second'], yv, s, multiplier))

    def back(p, c=1):
        return {t: c * coef * s ** t.count(yv) for t, coef in p.items()}
    sign = plan['sign'] and dict(plan['sign'], **{key: back(plan['sign'][key], multiplier if key == 'K' else 1)
                                                  for key in ('K', 'Fy', 'W') if key in plan['sign']})
    return dict(plan, H=back(plan['H']), T=back(plan['T']), k=back(plan['k'], multiplier), sign=sign,
                along=s)


def _ints(p):
    return [_ints(c) if isinstance(c, list) else int(c) for c in p]


def export(xv, yv, sigma, plan):
    """The plan in the engine's monomial strings, ready for JSON."""
    if plan.get('cover'):
        return dict(plan, x=xv, y=yv, first=export(xv, yv, sigma, plan['first']),
                    second=export(xv, yv, sigma, plan['second']))

    def eng(p, s=1):
        out = {}
        for (i, j), c in p.items():
            term = ''.join(sorted(xv * i + yv * j))
            out[term] = out.get(term, 0) + s * int(c)
        return {t: c for t, c in out.items() if c}
    def field(key, v):
        if isinstance(v, dict):
            return eng(v, sigma if key == 'K' else 1)
        if key == 'cases':
            return [[int(x0), how if isinstance(how, str) else int(how)] for x0, how in v]
        return _ints(v) if isinstance(v, list) else v
    sign = plan['sign'] and {k: field(k, v) for k, v in plan['sign'].items()}
    return dict(plan, x=xv, y=yv, H=eng(plan['H']), T=eng(plan['T']), k=eng(plan['k'], sigma),
                U=_ints(plan['U']), V=_ints(plan['V']), E=_ints(plan['E']), G=_ints(plan['G']), sign=sign)


def _beta_pos_cert(beta):
    """Certify `beta(x) > 0` for all integer `x` (degree 0 or 2), returning cert dict or None."""
    if not beta:
        return None
    if len(beta) == 1:
        return dict(kind='sum_pos', beta=beta, k=None) if beta[0] > 0 else None
    if len(beta) == 3 and beta[2] > 0:
        if beta[1] ** 2 < 4 * beta[2] * beta[0]:
            return dict(kind='sum_pos', beta=beta, k=None)
        k = (-beta[1]) // (2 * beta[2])
        if peval(beta, k) > 0 and peval(beta, k + 1) > 0:
            return dict(kind='sum_pos', beta=beta, k=k)
    return None


def search_quad(poly, budget=BUDGET_QUAD):
    """Search quadratic-in-y curves `A*y^2 + B(x)*y + C(x) = 0` via `Z = 2*A*y + B(x)`
    and conjugate linear identities `H * T0 = beta(x)^2 - alpha^2 * D(x)`."""
    found = quad_curve(poly)
    if not found:
        return None
    xv, yv, A, B, C, D, F_orig = found
    if _has_small_quad_point(A, B, C):
        return None
    # Build `Given` wrapper for the normalized curve `Z^2 - D(x) = 0` restricted to the
    # exact residue classes `(x, (2*A*y + B(x)) % m)` reached by integer solutions of `F_orig`.
    F_norm = b_add({(0, 2): 1}, b_x(scale(D, -1)))
    kept = {}

    def classes(m):
        if m not in kept:
            kept[m] = sorted({
                (x, (2 * A * y + peval(B, x)) % m)
                for x in range(m) for y in range(m)
                if value(F_orig, x, y, m) == 0
            })
        return kept[m]

    given = Given(F_norm)
    given.classes = classes
    tab = table()
    tried = 0
    for h in range(1, REACH + 1):
        for alpha, beta in _linear(h):
            if tried >= budget:
                return None
            tried += 1
            r = add(mul(beta, beta), scale(D, -(alpha * alpha)))
            mask = allowed(r, tab)
            if not mask:
                continue
            H_z = b_add({(0, 1): alpha}, b_x(beta))
            ds = tab.members(mask)
            full = {d for d in ds if residue_plan(given, H_z, d, deepest=True)}
            if not full:
                continue
            for kappa, d, U, V in norm_forms(r):
                if d not in full or kappa <= 0:
                    continue
                sign = None
                if d > 0:
                    sign = _beta_pos_cert(beta)
                    if sign is None:
                        continue
                    sign = dict(sign, kappa=kappa)
                bz = bezout(U, V)
                if bz is None:
                    continue
                E, G_bz, N = bz
                try:
                    fs = factor(N, max_prime=MAX_PRIME)
                except ValueError:
                    continue
                primes = sorted(set(fs))
                bad = [p for p in primes if p > 2 and negative_symbol(-d, p)]
                if any(p > LIMIT_P for p in bad):
                    continue
                # Pull H, T back to `(x, y)` via `Z = 2*A*y + B(x)`!
                Z_xy = b_add({(0, 1): 2 * A}, b_x(B))
                H_xy = b_add({k: alpha * c for k, c in Z_xy.items()}, b_x(beta))
                T0_xy = b_add({k: -alpha * c for k, c in Z_xy.items()}, b_x(beta))
                T_xy = {k: kappa * c for k, c in T0_xy.items()}
                # Exact identity check: `H_xy * T_xy - (U^2 + d*V^2) == (-4*A*kappa*alpha^2) * F_orig`.
                k_const = -4 * A * kappa * alpha * alpha
                lhs = b_add(b_mul(H_xy, T_xy), b_add(b_x(mul(U, U)), b_x(scale(mul(V, V), d))), -1)
                rhs = {k: k_const * c for k, c in F_orig.items()}
                if lhs != rhs:
                    continue
                if any(common_zero(F_orig, H_xy, T_xy, U, V, p) for p in bad):
                    continue
                res = residue_plan(given, H_z, d)
                if res is None:
                    continue
                plan = dict(
                    H=H_xy, T=T_xy, k={(0, 0): k_const}, U=U, V=V, d=d, kappa=kappa,
                    E=E, G=G_bz, N=N, primes=primes,
                    exponent=max((fs.count(p) for p in primes), default=0),
                    bad=bad, sign=sign, residues=res, tried=tried,
                )
                return export(xv, yv, 1, plan)
    return None


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        found = curve(poly) or cubic_curve(poly)
        if found and (plan := search(found[3])):
            xv, yv, sigma, _ = found
            return dict(method='quadratic_identity', poly=poly, variables=''.join(binders.values()),
                        args=list(binders), plan=export(xv, yv, sigma, plan))
        if plan := search_quad(poly):
            return dict(method='quadratic_identity', poly=poly, variables=''.join(binders.values()),
                        args=list(binders), plan=plan)
