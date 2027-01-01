"""Degree-bounded exact Buchberger / Hilbert Nullstellensatz refutation engine.

Tracks integer cofactors with a degree-ordered min-heap and Gebauer-Moller Product &
Chain Criteria, also detecting integer modular contradictions.
"""
from fractions import Fraction
import heapq
from math import gcd

from ilp_cert import _lcm_denoms
import poly

MAX_GB_DEG = 6
MAX_GB_BASIS = 40
MAX_GB_SPOLYS = 200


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
    """If monomial `b` divides `a`, return `a / b`, else None (two-pointer merge)."""
    if not b:
        return a
    if not a:
        return None
    out = []
    i, j, na, nb = 0, 0, len(a), len(b)
    while j < nb:
        vb, eb = b[j]
        while i < na and a[i][0] < vb:
            out.append(a[i])
            i += 1
        if i >= na or a[i][0] != vb or a[i][1] < eb:
            return None
        rem = a[i][1] - eb
        if rem:
            out.append((vb, rem))
        i += 1
        j += 1
    if i < na:
        out.extend(a[i:])
    return tuple(out)


def _mono_lcm(a, b):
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
            out.append((va, ea)); i += 1
        elif vb < va:
            out.append((vb, eb)); j += 1
        else:
            out.append((va, ea if ea >= eb else eb)); i += 1; j += 1
    if i < na:
        out.extend(a[i:])
    elif j < nb:
        out.extend(b[j:])
    return tuple(out)


def _mono_coprime(a, b):
    i, j, na, nb = 0, 0, len(a), len(b)
    while i < na and j < nb:
        va, vb = a[i][0], b[j][0]
        if va == vb:
            return False
        if va < vb:
            i += 1
        else:
            j += 1
    return True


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
                # Law 8: primitive GCD content division across cofactors, R, and rem.
                g_all = gcd(mod_g, abs(c0), *(abs(c) for q in cofs_z for c in q.values()))
                if g_all > 1:
                    cofs_z = [{mo: c // g_all for mo, c in q.items()} for q in cofs_z]
                    gz = {mo: c // g_all for mo, c in gz.items()}
                    c0 //= g_all
                    mod_g //= g_all
                if mod_g > 1 and c0 % mod_g != 0:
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
