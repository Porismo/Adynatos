"""Exact rational LDL^T sum-of-squares (SOS), Positivstellensatz, and bounding boxes.

Uses Tarjan connected-component block decomposition for multi-variable SOS and
single-pass Schur-complement bounding boxes.
"""
from fractions import Fraction
from math import gcd, isqrt, lcm

from ilp_cert import _lcm_denoms, prove_ilp
import poly

MAX_SOS_VARS = 16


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
