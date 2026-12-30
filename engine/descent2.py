"""Certified 2-descent for homogeneous quartic equations `A * (x^4 - y^4) = B * z^4` (`x*y*z ≠ 0`).

Reduces to primitive coprime solutions (`Descent2.strip_gcd`), decomposes `(x-y, x+y, x^2+y^2)`
into covering spaces `d1^2 * u^8 + d2^2 * v^8 = 2 * d3 * w^4` (`Descent2.covering_decomp`),
splits each prime factor of `2 * A * B`, and closes every covering space using:
  - Fermat's right-triangle theorem (`Descent2.close_flt4`),
  - Kernel-checked local insolubility (`Descent2.close_local_mod` + `decide +kernel`),
  - Sophie Germain factorization (`Descent2.close_sophie_germain`), or
  - Pythagorean 2-descent (`Descent2.pythagorean_split` + `close_pythagorean_local` / `close_pythagorean_mod16`).
"""
from math import gcd, isqrt

from curve_forms import factor, is_prime, valuation
import poly

LOCAL_MODS = [
    (4, 0), (8, 0), (16, 0), (32, 0), (64, 0),
    (3, 3), (9, 3), (5, 5), (7, 7), (13, 13), (17, 17),
    (25, 5), (11, 11), (19, 19), (23, 23), (29, 29), (31, 31), (37, 37), (41, 41),
]
PYTH_MODS = [3, 4, 5, 7, 8, 9, 13, 16, 17, 25, 27, 32]


def _local_unsat(c1, c2, c3, m, p, u_odd, v_odd, w_odd):
    """Exact Python mirror of `Adynatos.Descent2.localUnsat`."""
    us = sorted({pow(x, 8, m) for x in range(m) if not u_odd or x % 2 == 1})
    vs = sorted({pow(x, 8, m) for x in range(m) if not v_odd or x % 2 == 1})
    ws = sorted({pow(x, 4, m) for x in range(m) if not w_odd or x % 2 == 1})
    for a in us:
        for b in vs:
            for c in ws:
                if p:
                    z1 = (c1 * a) % p == 0
                    z2 = (c2 * b) % p == 0
                    z3 = (c3 * c) % p == 0
                    if (z1 and z2) or (z1 and z3) or (z2 and z3):
                        continue
                if (c1 * a + c2 * b) % m == (c3 * c) % m:
                    return False
    return True


def _pyth_local_unsat(cm, cn, p1, m, sign_neg=False):
    """Exact Python mirror of `Adynatos.Descent2.pythLocalUnsat`."""
    u4s = {pow(x, 4, m) for x in range(m) if m % 2 == 1 or x % 2 == 1}
    w2s = {pow(x, 2, m) for x in range(m) if m % 2 == 1 or x % 2 == 1}
    p1_u4s = {(p1 * u4) % m for u4 in u4s}
    for r in range(m):
        for s in range(m):
            if m % 2 == 0 and r % 2 == s % 2:
                continue
            if m % 3 == 0 and (cm * pow(r, 4, 3)) % 3 == 0 and (cn * pow(s, 4, 3)) % 3 == 0:
                continue
            mm = (cm * pow(r, 4, m)) % m
            nn = (cn * pow(s, 4, m)) % m
            diff = (nn * nn - mm * mm) % m if sign_neg else (mm * mm - nn * nn) % m
            summ = (mm * mm + nn * nn) % m
            if diff in p1_u4s and summ in w2s:
                return False
    return True


def _prime_power(n):
    """If `n = p^e` with `p` odd prime and `1 <= e <= 4`, return `(p, e)`, else None."""
    if n <= 1:
        return None
    try:
        fs = factor(n, max_prime=10 ** 6)
    except ValueError:
        return None
    ps = set(fs)
    if len(ps) != 1:
        return None
    p = next(iter(ps))
    e = len(fs)
    if p == 2 or e > 4:
        return None
    return p, e


def _close_covering(d1, d2, d3, u_odd, v_odd, w_odd, u_even, v_even):
    """Find a certified closer for `d1^2 * u^8 + d2^2 * v^8 = 2 * d3 * w^4`."""
    # Apply forced evenness `u = 2*u'` or `v = 2*v'` if `4 | d_other * var^4` with `v_2(d_other) < 2`.
    c1 = d1 * d1 * (256 if u_even else 1)
    c2 = d2 * d2 * (256 if v_even else 1)
    c3 = 2 * d3
    g = gcd(gcd(c1, c2), c3)
    c1 //= g
    c2 //= g
    c3 //= g

    # 1. Direct FLT4 closer: `u^8 + (k * v^4)^2 = w^4` (or swapped).
    if c1 == 1 and c3 == 1:
        k = isqrt(c2)
        if k * k == c2 and k > 0:
            return dict(kind='flt4', swap=False, k=k, g=g, c1=c1, c2=c2, c3=c3,
                        u_even=u_even, v_even=v_even)
    if c2 == 1 and c3 == 1:
        k = isqrt(c1)
        if k * k == c1 and k > 0:
            return dict(kind='flt4', swap=True, k=k, g=g, c1=c1, c2=c2, c3=c3,
                        u_even=u_even, v_even=v_even)

    # 2. Local modular obstruction (`localUnsat` via `decide +kernel`).
    for m, p in LOCAL_MODS:
        uo = u_odd and (m % 2 == 0)
        vo = v_odd and (m % 2 == 0)
        wo = w_odd and (m % 2 == 0)
        if _local_unsat(c1, c2, c3, m, p, uo, vo, wo):
            return dict(kind='local_mod', m=m, p=p, u_odd=uo, v_odd=vo, w_odd=wo,
                        g=g, c1=c1, c2=c2, c3=c3, u_even=u_even, v_even=v_even)

    # 3. Sophie Germain closer: `u^8 + 4 * v^8 = K * w^4` (or swapped) with `K = p^e != 5`.
    if (c1 == 1 and c2 == 4 and u_odd) or (c2 == 1 and c1 == 4 and v_odd):
        swap = (c2 == 1 and c1 == 4)
        pp = _prime_power(c3)
        if pp is not None and c3 != 5:
            p_sg, _ = pp
            return dict(kind='sophie_germain', swap=swap, K=c3, p=p_sg,
                        g=g, c1=c1, c2=c2, c3=c3, u_even=u_even, v_even=v_even)

    # 4. Pythagorean 2-descent: `(p1 * u^4)^2 + (2 * q2 * v^4)^2 = w^4` (or swapped).
    if c3 == 1 and w_odd:
        s1, s2 = isqrt(c1), isqrt(c2)
        if s1 * s1 == c1 and s2 * s2 == c2:
            for swap, (a, b, a_odd) in ((False, (s1, s2, u_odd)), (True, (s2, s1, v_odd))):
                if a % 2 == 1 and b % 2 == 0 and a_odd:
                    p1 = a
                    q2 = b // 2
                    pp = _prime_power(q2)
                    if pp is None:
                        continue
                    q_prime, _ = pp
                    # `pythagorean_split` produces two cases: `(cm=q2, cn=1)` and `(cm=1, cn=q2)`
                    # (each with `signNeg=False` since `hm1 : p1 * u^4 = m^2 - n^2`).
                    sub_closers = []
                    ok = True
                    for cm, cn in ((q2, 1), (1, q2)):
                        cl = None
                        for pm in PYTH_MODS:
                            if _pyth_local_unsat(cm, cn, p1, pm, False):
                                cl = dict(kind='pyth_local', m=pm)
                                break
                        if cl is None and cm == 1 and is_prime(p1) and p1 % 4 == 3 and (p1 + 1) % 16 != 0:
                            cl = dict(kind='pyth_mod16')
                        if cl is None:
                            ok = False
                            break
                        sub_closers.append(cl)
                    if ok:
                        return dict(kind='pythagorean', swap=swap, p1=p1, q2=q2, q=q_prime,
                                    sub=sub_closers, g=g, c1=c1, c2=c2, c3=c3,
                                    u_even=u_even, v_even=v_even)
    return None


def solve_quartic(A, B):
    """Build a complete certified 2-descent plan for `A * (x^4 - y^4) = B * z^4` (`x*y*z ≠ 0`).

    Requires `A > 0`, `B > 0`, `gcd(A, B) = 1`, and `B` fourth-power-free.
    Returns a complete plan dict or None.
    """
    if A <= 0 or B <= 0:
        return None
    try:
        fA = factor(A, max_prime=10 ** 6) if A > 1 else []
        fB = factor(B, max_prime=10 ** 6) if B > 1 else []
    except ValueError:
        return None
    # Check B is fourth-power-free.
    if any(fB.count(p) >= 4 for p in set(fB)):
        return None

    odd_ps = sorted({p for p in fA + fB if p != 2})
    if len(odd_ps) > 4:
        return None

    # Compute forced residue r_p = (v_p(B) - v_p(A)) % 4 for each odd prime p.
    prime_specs = []
    for p in odd_ps:
        r = (valuation(B, p) - valuation(A, p)) % 4
        if r == 0:
            opts = [(0, 0, 0)]
        elif p % 4 == 3:
            opts = [(r, 0, 0), (0, r, 0)]
        else:
            opts = [(r, 0, 0), (0, r, 0), (0, 0, r)]
        prime_specs.append(dict(p=p, r=r, opts=opts))

    v2A = valuation(A, 2)
    v2B = valuation(B, 2)
    odd_even_alive = (v2A % 4 == v2B % 4)
    e_other = (v2B - v2A - 2) % 4

    def build_odd_tree(idx, e1, e2, e3, par_info):
        if idx == len(prime_specs):
            d1 = par_info['d1_2'] * e1
            d2 = par_info['d2_2'] * e2
            d3 = par_info['d3_2'] * e3
            closer = _close_covering(
                d1, d2, d3,
                par_info['u_odd'], par_info['v_odd'], par_info['w_odd'],
                par_info['u_even'], par_info['v_even'],
            )
            if closer is None:
                return None
            return dict(kind='leaf', d1=d1, d2=d2, d3=d3, closer=closer)
        spec = prime_specs[idx]
        p = spec['p']
        children = []
        for a1, a2, a3 in spec['opts']:
            ch = build_odd_tree(idx + 1, e1 * (p ** a1), e2 * (p ** a2), e3 * (p ** a3), par_info)
            if ch is None:
                return None
            children.append(dict(exps=[a1, a2, a3], child=ch))
        return dict(kind='prime_split', p=p, r=spec['r'], children=children)

    # Build the 3 top-level 2-adic branches:
    #   0: odd-even (`d1, d2, d3, u, v, w` all odd)
    #   1: both-odd-1 (`d1 % 4 = 2, u odd, d3 % 4 = 2, w odd, 4 | d2 * v^4`)
    #   2: both-odd-2 (`d2 % 4 = 2, v odd, d3 % 4 = 2, w odd, 4 | d1 * u^4`)
    if odd_even_alive:
        oe_info = dict(d1_2=1, d2_2=1, d3_2=1, u_odd=True, v_odd=True, w_odd=True,
                       u_even=False, v_even=False)
        oe_tree = build_odd_tree(0, 1, 1, 1, oe_info)
        if oe_tree is None:
            return None
    else:
        oe_tree = dict(kind='dead_two_odd_even')

    bo1_info = dict(d1_2=2, d2_2=2 ** e_other, d3_2=2, u_odd=True, v_odd=False, w_odd=True,
                    u_even=False, v_even=(e_other < 2))
    bo1_tree = build_odd_tree(0, 1, 1, 1, bo1_info)
    if bo1_tree is None:
        return None

    bo2_info = dict(d1_2=2 ** e_other, d2_2=2, d3_2=2, u_odd=False, v_odd=True, w_odd=True,
                    u_even=(e_other < 2), v_even=False)
    bo2_tree = build_odd_tree(0, 1, 1, 1, bo2_info)
    if bo2_tree is None:
        return None

    return dict(
        A=A, B=B, odd_ps=odd_ps, prime_specs=prime_specs,
        v2A=v2A, v2B=v2B, e_other=e_other,
        odd_even=oe_tree, both_odd_1=bo1_tree, both_odd_2=bo2_tree,
    )


def parse_quartic(record):
    """Detect `A * (x^4 - y^4) = B * z^4` with `x * y * z ≠ 0` in a `Probe.lean` record."""
    eqs = []
    for t in record.get('polynomials', ()):
        try:
            eqs.append(poly.from_tree(t))
        except ValueError:
            continue
    diseqs = []
    for item in record.get('disequalities', ()):
        try:
            diseqs.append(poly.from_tree(item['poly']))
        except ValueError:
            continue

    for eq_idx, e in enumerate(eqs):
        if len(e) != 3 or poly.degree(e) != 4:
            continue
        # Must be pure 4th powers of 3 distinct variables: `c_x * vx^4 + c_y * vy^4 + c_z * vz^4`.
        pure = []
        ok = True
        for m, c in e.items():
            if len(m) == 1 and m[0][1] == 4:
                pure.append((m[0][0], c))
            else:
                ok = False
                break
        if not ok or len(pure) != 3:
            continue
        # Find two variables with opposite coefficients: `c_a == -c_b`.
        pair = None
        for i in range(3):
            for j in range(i + 1, 3):
                if pure[i][1] == -pure[j][1]:
                    k = 3 - i - j
                    pair = (pure[i], pure[j], pure[k])
                    break
            if pair:
                break
        if pair is None:
            continue
        (vx, cx), (vy, cy), (vz, cz) = pair
        # Equation is `cx * (vx^4 - vy^4) + cz * vz^4 = 0`, i.e., `cx * (vx^4 - vy^4) = (-cz) * vz^4`.
        A_raw, B_raw = cx, -cz
        if A_raw < 0:
            A_raw, B_raw = -A_raw, -B_raw
        if B_raw < 0:
            # Swap vx and vy: `A_raw * (vy^4 - vx^4) = (-B_raw) * vz^4`.
            vx, vy = vy, vx
            B_raw = -B_raw
        if A_raw <= 0 or B_raw <= 0:
            continue
        g = gcd(A_raw, B_raw)
        A, B = A_raw // g, B_raw // g
        # Check `vx * vy * vz ≠ 0` is given in `disequalities`.
        prod_mono = tuple(sorted([(vx, 1), (vy, 1), (vz, 1)]))
        nz_kind = None
        nz_poly = None
        for d in diseqs:
            if len(d) == 1 and prod_mono in d:
                nz_kind = 'prod'
                nz_poly = d
                break
        if nz_kind is None:
            singles = {next(iter(d))[0][0] for d in diseqs if len(d) == 1 and len(next(iter(d))) == 1 and next(iter(d))[0][1] == 1}
            if {vx, vy, vz}.issubset(singles):
                nz_kind = 'separate'
        if nz_kind is None:
            continue
        return dict(vx=vx, vy=vy, vz=vz, eq_poly=e, A=A, B=B, g=g, nz_kind=nz_kind, nz_poly=nz_poly)
    return None


def discover(record):
    """`theorems.py` registry entrypoint for certified 2-descent."""
    parsed = parse_quartic(record)
    if parsed is None:
        return None
    plan = solve_quartic(parsed['A'], parsed['B'])
    if plan is None:
        return None
    args = [parsed['vx'], parsed['vy'], parsed['vz']]
    return dict(
        method='descent2',
        poly=None,
        variables=['x', 'y', 'z'],
        args=args,
        plan=dict(plan, parsed=parsed),
    )


# ---------------------------------------------------------------------------
# Lean proof emission against `lean/Descent2.lean`
# ---------------------------------------------------------------------------

def _emit_leaf(leaf, pad, u_odd, v_odd, w_odd):
    d1, d2, d3 = leaf['d1'], leaf['d2'], leaf['d3']
    cl = leaf['closer']
    g = cl['g']
    c1, c2, c3 = cl['c1'], cl['c2'], cl['c3']
    u_even, v_even = cl['u_even'], cl['v_even']
    L = [f'{pad}subst hd1_eq hd2_eq hd3_eq']
    u_var, v_var = 'u', 'v'
    if u_even:
        L += [
            f'{pad}obtain ⟨u\', rfl⟩ := Adynatos.Descent2.even_of_four_dvd_mul_pow4 (by decide) h4_other',
            f'{pad}have hu\'_pos : 0 < u\' := by linarith only [hu]',
        ]
        u_var = 'u\''
    if v_even:
        L += [
            f'{pad}obtain ⟨v\', rfl⟩ := Adynatos.Descent2.even_of_four_dvd_mul_pow4 (by decide) h4_other',
            f'{pad}have hv\'_pos : 0 < v\' := by linarith only [hv]',
        ]
        v_var = 'v\''
    L += [
        f'{pad}have hred : ({c1} : ℤ) * {u_var} ^ 8 + ({c2} : ℤ) * {v_var} ^ 8 = ({c3} : ℤ) * w ^ 4 := by',
        f'{pad}  apply mul_left_cancel₀ (by norm_num : ({g} : ℤ) ≠ 0)',
        f'{pad}  linear_combination hcov',
    ]
    kind = cl['kind']
    if kind == 'flt4':
        k = cl['k']
        a_v, b_v = (v_var, u_var) if cl['swap'] else (u_var, v_var)
        a_pos = ('hv\'_pos' if v_even else 'hv') if cl['swap'] else ('hu\'_pos' if u_even else 'hu')
        b_pos = ('hu\'_pos' if u_even else 'hu') if cl['swap'] else ('hv\'_pos' if v_even else 'hv')
        L.append(
            f'{pad}exact Adynatos.Descent2.close_flt4 (k := {k}) {a_pos}.ne\' {b_pos}.ne\' hw.ne\' '
            f'(by norm_num) (by linear_combination hred)'
        )
    elif kind == 'local_mod':
        m, p = cl['m'], cl['p']
        uo_s = 'true' if cl['u_odd'] else 'false'
        vo_s = 'true' if cl['v_odd'] else 'false'
        wo_s = 'true' if cl['w_odd'] else 'false'
        hu_arg = '(fun _ => ⟨by decide, hu_odd⟩)' if cl['u_odd'] else '(fun h => by cases h)'
        hv_arg = '(fun _ => ⟨by decide, hv_odd⟩)' if cl['v_odd'] else '(fun h => by cases h)'
        hw_arg = '(fun _ => ⟨by decide, hw_odd⟩)' if cl['w_odd'] else '(fun h => by cases h)'
        if p == 0:
            hprim = '(Or.inl rfl)'
        else:
            # Show `p ∣ c1 * u'^8 → p ∣ d1 * u^4` etc. using `Prime p` and odd `p`!
            L += [
                f'{pad}have hprim_mod : ({p} : ℕ) ∣ {m} ∧',
                f'{pad}    ¬ (({p} : ℤ) ∣ ({c1} : ℤ) * {u_var} ^ 8 ∧ ({p} : ℤ) ∣ ({c2} : ℤ) * {v_var} ^ 8) ∧',
                f'{pad}    ¬ (({p} : ℤ) ∣ ({c1} : ℤ) * {u_var} ^ 8 ∧ ({p} : ℤ) ∣ ({c3} : ℤ) * w ^ 4) ∧',
                f'{pad}    ¬ (({p} : ℤ) ∣ ({c2} : ℤ) * {v_var} ^ 8 ∧ ({p} : ℤ) ∣ ({c3} : ℤ) * w ^ 4) := by',
                f'{pad}  have hp : Nat.Prime {p} := by norm_num',
                f'{pad}  have hpz : Prime ({p} : ℤ) := Nat.prime_iff_prime_int.mp hp',
                f'{pad}  have hcop_p := hodd_cop {p} hp (by decide)',
                f'{pad}  have h2p : ¬ ({p} : ℤ) ∣ 2 := by decide',
                f'{pad}  have to1 : ({p} : ℤ) ∣ ({c1} : ℤ) * {u_var} ^ 8 → ({p} : ℤ) ∣ ({d1} : ℤ) * {"(2 * u\')" if u_even else "u"} ^ 4 := by',
                f'{pad}    intro h; have h1 : ({p} : ℤ) ∣ (({d1} : ℤ) * {"(2 * u\')" if u_even else "u"} ^ 4) ^ 2 := by',
                f'{pad}      exact dvd_trans h ⟨({g} : ℤ), by ring⟩',
                f'{pad}    exact hpz.dvd_of_dvd_pow h1',
                f'{pad}  have to2 : ({p} : ℤ) ∣ ({c2} : ℤ) * {v_var} ^ 8 → ({p} : ℤ) ∣ ({d2} : ℤ) * {"(2 * v\')" if v_even else "v"} ^ 4 := by',
                f'{pad}    intro h; have h1 : ({p} : ℤ) ∣ (({d2} : ℤ) * {"(2 * v\')" if v_even else "v"} ^ 4) ^ 2 := by',
                f'{pad}      exact dvd_trans h ⟨({g} : ℤ), by ring⟩',
                f'{pad}    exact hpz.dvd_of_dvd_pow h1',
                f'{pad}  have to3 : ({p} : ℤ) ∣ ({c3} : ℤ) * w ^ 4 → ({p} : ℤ) ∣ ({d3} : ℤ) * w ^ 4 := by',
                f'{pad}    intro h; have h1 : ({p} : ℤ) ∣ 2 * (({d3} : ℤ) * w ^ 4) := by',
                f'{pad}      exact dvd_trans h ⟨({g} : ℤ), by ring⟩',
                f'{pad}    exact (hpz.dvd_or_dvd h1).resolve_left h2p',
                f'{pad}  exact ⟨by decide, fun ⟨a, b⟩ => hcop_p.1 ⟨to1 a, to2 b⟩, fun ⟨a, b⟩ => hcop_p.2.1 ⟨to1 a, to3 b⟩, fun ⟨a, b⟩ => hcop_p.2.2 ⟨to2 a, to3 b⟩⟩',
            ]
            hprim = '(Or.inr hprim_mod)'
        L.append(
            f'{pad}exact Adynatos.Descent2.close_local_mod (c1 := {c1}) (c2 := {c2}) (c3 := {c3}) '
            f'(m := {m}) (p := {p}) (uOdd := {uo_s}) (vOdd := {vo_s}) (wOdd := {wo_s}) '
            f'(by decide) (by decide +kernel) {hu_arg} {hv_arg} {hw_arg} {hprim} hred'
        )
    elif kind == 'sophie_germain':
        a_v, b_v = (v_var, u_var) if cl['swap'] else (u_var, v_var)
        a_pos = ('hv\'_pos' if v_even else 'hv') if cl['swap'] else ('hu\'_pos' if u_even else 'hu')
        b_pos = ('hu\'_pos' if u_even else 'hu') if cl['swap'] else ('hv\'_pos' if v_even else 'hv')
        a_odd_h = 'hv_odd' if cl['swap'] else 'hu_odd'
        K, p_sg = cl['K'], cl['p']
        L += [
            f'{pad}have hcop_sg : IsCoprime {a_v} (2 * {b_v}) := by',
            f'{pad}  rw [Int.isCoprime_iff_nat_coprime]',
            f'{pad}  by_contra hnc',
            f'{pad}  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc',
            f'{pad}  have q1 : (q : ℤ) ∣ {a_v} := Int.natCast_dvd.mpr hqa',
            f'{pad}  have q2 : (q : ℤ) ∣ 2 * {b_v} := Int.natCast_dvd.mpr hqb',
            f'{pad}  have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := q1; omega',
            f'{pad}  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq',
            f'{pad}  have hq_not2 : ¬ (q : ℤ) ∣ 2 := by',
            f'{pad}    intro h',
            f'{pad}    have h2 : q ∣ 2 := by exact_mod_cast h',
            f'{pad}    have hle := Nat.le_of_dvd (by decide) h2',
            f'{pad}    have hge := hq.two_le',
            f'{pad}    omega',
            f'{pad}  have q_b : (q : ℤ) ∣ {b_v} := (hqz.dvd_or_dvd q2).resolve_left hq_not2',
            f'{pad}  have hcop_q := (hodd_cop q hq hq2).1',
            f'{pad}  exact hcop_q ⟨dvd_mul_of_dvd_right (dvd_pow {"(dvd_mul_of_dvd_right q_b 2)" if (u_even and cl["swap"]) else ("(dvd_mul_of_dvd_right q1 2)" if u_even else ("q_b" if cl["swap"] else "q1"))} (by decide : 4 ≠ 0)) _, '
            f'dvd_mul_of_dvd_right (dvd_pow {"(dvd_mul_of_dvd_right q_b 2)" if (v_even and not cl["swap"]) else ("(dvd_mul_of_dvd_right q1 2)" if v_even else ("q1" if cl["swap"] else "q_b"))} (by decide : 4 ≠ 0)) _⟩',
            f'{pad}exact Adynatos.Descent2.close_sophie_germain (K := {K}) (p := {p_sg}) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) hcop_sg {a_pos}.ne\' {b_pos}.ne\' hw.ne\' (by linear_combination hred)',
        ]
    elif kind == 'pythagorean':
        p1, q2, q_prime = cl['p1'], cl['q2'], cl['q']
        a_v, b_v = (v_var, u_var) if cl['swap'] else (u_var, v_var)
        a_pos = ('hv\'_pos' if v_even else 'hv') if cl['swap'] else ('hu\'_pos' if u_even else 'hu')
        b_pos = ('hu\'_pos' if u_even else 'hu') if cl['swap'] else ('hv\'_pos' if v_even else 'hv')
        a_odd_h = 'hv_odd' if cl['swap'] else 'hu_odd'
        # Prove `IsCoprime (p1 * a_v^4) (2 * q2 * b_v^4)` from `hodd_cop` + parity of `p1 * a_v^4`.
        da, db = (d2, d1) if cl['swap'] else (d1, d2)
        L += [
            f'{pad}have hcop_py : IsCoprime (({p1} : ℤ) * {a_v} ^ 4) (2 * ({q2} : ℤ) * {b_v} ^ 4) := by',
            f'{pad}  rw [Int.isCoprime_iff_nat_coprime]',
            f'{pad}  by_contra hnc',
            f'{pad}  obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc',
            f'{pad}  have d_a : (q : ℤ) ∣ ({p1} : ℤ) * {a_v} ^ 4 := Int.natCast_dvd.mpr hq1',
            f'{pad}  have d_b : (q : ℤ) ∣ 2 * ({q2} : ℤ) * {b_v} ^ 4 := Int.natCast_dvd.mpr hq2',
            f'{pad}  have hq2_ne : q ≠ 2 := by',
            f'{pad}    rintro rfl',
            f'{pad}    have ha4 : {a_v} ^ 4 % 2 = 1 := by',
            f'{pad}      obtain ⟨k, hk⟩ : ∃ k, {a_v} = 2 * k + 1 := ⟨{a_v} / 2, by omega⟩',
            f'{pad}      rw [hk]; have : (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by ring',
            f'{pad}      omega',
            f'{pad}    have hp1a : (({p1} : ℤ) * {a_v} ^ 4) % 2 = 1 := by rw [Int.mul_emod, ha4]; norm_num',
            f'{pad}    obtain ⟨t, ht⟩ := d_a; omega',
            f'{pad}  have hcop_q := (hodd_cop q hq hq2_ne).1',
            f'{pad}  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq',
            f'{pad}  have to_a : (q : ℤ) ∣ ({da} : ℤ) * {"(2 * " + a_v + ")" if (v_even if cl["swap"] else u_even) else a_v} ^ 4 := by',
            f'{pad}    have hsq : (q : ℤ) ∣ (({da} : ℤ) * {"(2 * " + a_v + ")" if (v_even if cl["swap"] else u_even) else a_v} ^ 4) ^ 2 := by',
            f'{pad}      exact dvd_trans (dvd_pow d_a (by decide : 2 ≠ 0)) ⟨({g} : ℤ), by ring⟩',
            f'{pad}    exact hpz_of_q',
        ]
        # Clean up `to_a` / `to_b` using `hqz.dvd_of_dvd_pow` directly!
        L.pop()
        a_full = f'(2 * {a_v})' if (v_even if cl['swap'] else u_even) else a_v
        b_full = f'(2 * {b_v})' if (u_even if cl['swap'] else v_even) else b_v
        L += [
            f'{pad}    exact hqz.dvd_of_dvd_pow hsq',
            f'{pad}  have to_b : (q : ℤ) ∣ ({db} : ℤ) * {b_full} ^ 4 := by',
            f'{pad}    have hsq : (q : ℤ) ∣ (({db} : ℤ) * {b_full} ^ 4) ^ 2 := by',
            f'{pad}      exact dvd_trans (dvd_pow d_b (by decide : 2 ≠ 0)) ⟨({g} : ℤ), by ring⟩',
            f'{pad}    exact hqz.dvd_of_dvd_pow hsq',
            f'{pad}  exact hcop_q {"⟨to_b, to_a⟩" if cl["swap"] else "⟨to_a, to_b⟩"}',
            f'{pad}obtain ⟨r, s, hr, hs, hcop_rs, hpar_rs, hbranch⟩ := Adynatos.Descent2.pythagorean_split '
            f'(p1 := {p1}) (q2 := {q2}) (q := {q_prime}) (by norm_num) (by norm_num) (by norm_num) (by decide) '
            f'(by norm_num) (by norm_num) {a_pos} {b_pos} hw {a_odd_h} hcop_py (by linear_combination hred)',
            f'{pad}rcases hbranch with ⟨hcop_mn, hdiff_py, hsum_py⟩ | ⟨hcop_mn, hdiff_py, hsum_py⟩',
        ]
        for idx_b, (cm, cn, sub_cl) in enumerate(((q2, 1, cl['sub'][0]), (1, q2, cl['sub'][1]))):
            sp = pad + '· '
            if sub_cl['kind'] == 'pyth_local':
                pm = sub_cl['m']
                L.append(
                    f'{sp}exact Adynatos.Descent2.close_pythagorean_local '
                    f'(cm := {cm}) (cn := {cn}) (p1 := {p1}) (m := {pm}) (signNeg := false) '
                    f'(by decide) (by decide +kernel) (by simpa using hcop_mn) hpar_rs {a_odd_h} hw_odd '
                    f'(by simpa using hdiff_py) (by simpa using hsum_py)'
                )
            else:
                L += [
                    f'{sp}have hcop_rq2 : IsCoprime r (({q2} : ℤ) * s) := by',
                    f'{pad}    have hcop_rq : IsCoprime r ({q2} : ℤ) := by',
                    f'{pad}      rw [Int.isCoprime_iff_nat_coprime]; by_contra hnc',
                    f'{pad}      obtain ⟨t, ht, htr, htq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc',
                    f'{pad}      have htz : Prime (t : ℤ) := Nat.prime_iff_prime_int.mp ht',
                    f'{pad}      have dt_r : (t : ℤ) ∣ r := Int.natCast_dvd.mpr htr',
                    f'{pad}      have dt_q : (t : ℤ) ∣ ({q2} : ℤ) := Int.natCast_dvd.mpr htq',
                    f'{pad}      have dt_lhs : (t : ℤ) ∣ ({p1} : ℤ) * {a_v} ^ 4 := by',
                    f'{pad}        rw [hdiff_py]; exact dvd_sub (dvd_pow (dvd_pow dt_r (by decide : 4 ≠ 0)) (by decide : 2 ≠ 0)) (dvd_pow (dvd_mul_of_dvd_left dt_q _) (by decide : 2 ≠ 0))',
                    f'{pad}      have dt_rhs : (t : ℤ) ∣ 2 * ({q2} : ℤ) * {b_v} ^ 4 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dt_q 2) _',
                    f'{pad}      exact htz.not_isUnit (hcop_py.isUnit_of_dvd\' dt_lhs dt_rhs)',
                    f'{pad}    exact hcop_rq.mul_right hcop_rs',
                    f'{pad}  exact Adynatos.Descent2.close_pythagorean_mod16 (p := {p1}) (by norm_num) rfl '
                    f'(by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hs {a_pos} {a_odd_h} '
                    f'hcop_rq2 hpar_rs hdiff_py',
                ]
    return L


def _fact_eq_term(n, p):
    e = valuation(n, p)
    m = n // (p ** e)
    return (
        f'Adynatos.Descent2.nat_factorization_eq (n := {n}) (p := {p}) (e := {e}) (m := {m}) '
        f'(by norm_num) (by decide) (by norm_num)'
    )


def _dvd_prod_zero_term(n, all_ps, k, ne_exprs):
    ps_s = '[' + ', '.join(str(p) for p in all_ps) + ']'
    prod_ps = 1
    for p in all_ps:
        prod_ps *= p
    quot = (prod_ps ** k) // n
    if len(all_ps) == 1:
        hall = f'(by rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨by norm_num, {ne_exprs[0]}⟩)'
    else:
        arms = ' | '.join('rfl' for _ in all_ps)
        tacs = '; '.join(f'exact ⟨by norm_num, {ne}⟩' for ne in ne_exprs)
        # Use `<;>`? Each arm needs its own `ne`! Use `·` bullets inside `by`? Simpler: `first` or explicit `·`!
        hall = '(by rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ' + arms + ' <;> exact ⟨by norm_num, by assumption⟩)'
    return (
        f'Adynatos.Descent2.factorization_eq_zero_of_dvd_prod hq {ps_s} {k} '
        f'{hall} ⟨{quot}, by simp only [List.prod_cons, List.prod_nil]; norm_num⟩'
    )


def _emit_odd_tree(node, pad, odd_ps, A, B, v2_exps, u_odd, v_odd, w_odd, depth=0):
    """Recursively emit prime-splitting Lean tactics for the odd primes of `A * B`, then resolve `(d1, d2, d3)`."""
    if node['kind'] == 'leaf':
        all_ps = [2] + odd_ps
        d1, d2, d3 = node['d1'], node['d2'], node['d3']
        L = []
        for idx_d, (dname, hpos, target, hf) in enumerate((
            ('d1', 'hd1', d1, 'hf1'),
            ('d2', 'hd2', d2, 'hf2'),
            ('d3', 'hd3', d3, 'hf3'),
        )):
            L += [
                f'{pad}have h{dname}_eq : {dname} = ({target} : ℤ) := by',
                f'{pad}  have hnat : {dname}.natAbs = {target} := by',
                f'{pad}    apply Nat.eq_of_factorization_eq (Int.natAbs_pos.mpr {hpos}.ne\').ne\' (by norm_num)',
                f'{pad}    intro q',
                f'{pad}    by_cases hq : q.Prime',
                f'{pad}    ·',
            ]
            conds = ' ∨ '.join(f'q = {p}' for p in all_ps)
            L.append(f'{pad}      by_cases hmem : {conds}')
            L.append(f'{pad}      · rcases hmem with ' + ' | '.join('rfl' for _ in all_ps))
            for p in all_ps:
                hval = f'hv_{dname}_{p}'
                L.append(f'{pad}        · rw [{hval}]; exact ({_fact_eq_term(target, p)}).symm')
            ne_names = [f'hq_ne_{p}' for p in all_ps]
            if len(all_ps) == 1:
                unpack = f'{pad}      · have {ne_names[0]} : q ≠ {all_ps[0]} := hmem'
            else:
                pat = '⟨' + ', '.join(ne_names) + '⟩'
                unpack = f'{pad}      · push Not at hmem; obtain {pat} := hmem'
            L += [
                unpack,
                f'{pad}        have hq_other := hno_other q hq ' + ' '.join(ne_names),
                f'{pad}        have htar0 : ({target} : ℕ).factorization q = 0 := {_dvd_prod_zero_term(target, all_ps, 3, ne_names)}',
                f'{pad}        omega',
                f'{pad}    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]',
                f'{pad}  omega',
            ]
        return L + _emit_leaf(node, pad, u_odd, v_odd, w_odd)

    p = node['p']
    r = node['r']
    eA, eB = valuation(A, p), valuation(B, p)
    L = [
        f'{pad}have hval_{p} := Adynatos.Descent2.odd_prime_val (p := {p}) (r := {r}) '
        f'(by norm_num) (by norm_num) hd1 hd2 hd3 hu hv hw hz\' hprod hf1 hf2 hf3 '
        f'(hodd_cop {p} (by norm_num) (by decide)) (by norm_num) (by decide) '
        f'(by have hAf : ({A} : ℤ).natAbs.factorization {p} = {eA} := {_fact_eq_term(A, p)}; '
        f'have hBf : ({B} : ℤ).natAbs.factorization {p} = {eB} := {_fact_eq_term(B, p)}; '
        f'rw [hAf, hBf]; try decide)',
    ]
    if r == 0:
        L += [
            f'{pad}rcases hval_{p} with ⟨_, hv_d1_{p}, hv_d2_{p}, hv_d3_{p}⟩ | ⟨hr0, _⟩ | ⟨hr0, _⟩ | ⟨hr0, _⟩',
            f'{pad}swap; exact (hr0 rfl).elim; swap; exact (hr0 rfl).elim; swap; exact (hr0 rfl).elim',
        ]
        # Actually clean `rcases` with `·`:
        L.pop()
        L.pop()
        L += [
            f'{pad}rcases hval_{p} with ⟨_, hv_d1_{p}, hv_d2_{p}, hv_d3_{p}⟩ | ⟨hr0, _⟩ | ⟨hr0, _⟩ | ⟨hr0, _⟩',
            f'{pad}·',
        ]
        L += _emit_odd_tree(node['children'][0]['child'], pad + '  ', odd_ps, A, B, v2_exps, u_odd, v_odd, w_odd, depth + 1)
        L += [
            f'{pad}· exact (hr0 rfl).elim',
            f'{pad}· exact (hr0 rfl).elim',
            f'{pad}· exact (hr0 rfl).elim',
        ]
        return L

    # r != 0: 3 disjuncts (first `r = 0` impossible; if `p % 4 == 3`, 4th disjunct impossible by `h3mod4`).
    L.append(f'{pad}rcases hval_{p} with ⟨hr0, _⟩ | ⟨_, hv_d1_{p}, hv_d2_{p}, hv_d3_{p}⟩ | '
             f'⟨_, hv_d2_{p}, hv_d1_{p}, hv_d3_{p}⟩ | ⟨_, hv_d3_{p}, hv_d1_{p}, hv_d2_{p}⟩')
    L.append(f'{pad}· norm_num at hr0')
    for idx_c, ch in enumerate(node['children']):
        L.append(f'{pad}·')
        L += _emit_odd_tree(ch['child'], pad + '  ', odd_ps, A, B, v2_exps, u_odd, v_odd, w_odd, depth + 1)
    if p % 4 == 3:
        L += [
            f'{pad}· exfalso',
            f'{pad}  have hpd3 : ({p} : ℤ) ∣ d3 := by',
            f'{pad}    have h1 : {p} ^ 1 ∣ d3.natAbs := dvd_trans (Nat.pow_dvd_pow {p} (by omega : 1 ≤ d3.natAbs.factorization {p})) (Nat.ordProj_dvd d3.natAbs {p})',
            f'{pad}    simpa using Int.natCast_dvd.mpr h1',
            f'{pad}  exact h3mod4 {p} (by norm_num) (by decide) (dvd_mul_of_dvd_left hpd3 _)',
        ]
    return L


def emit(_poly, variables, plan):
    """Emit `(prop_str, proof_str)` for a certified 2-descent plan."""
    parsed = plan['parsed']
    A, B, g = parsed['A'], parsed['B'], parsed['g']
    odd_ps = plan['odd_ps']
    all_ps = [2] + odd_ps
    vx, vy, vz = parsed['vx'], parsed['vy'], parsed['vz']
    names = {vx: 'x', vy: 'y', vz: 'z'}
    eq_str = poly.to_lean(parsed['eq_poly'], names)

    if parsed['nz_kind'] == 'prod':
        nz_str = poly.to_lean(parsed['nz_poly'], names)
        prop = f'∀ x y z : ℤ, ({eq_str} = 0) → ({nz_str} ≠ 0) → False'
        intro_lines = [
            'intro x y z heq hnz_raw',
            'have hnz : x * y * z ≠ 0 := by intro h; apply hnz_raw; linear_combination '
            f'({next(iter(parsed["nz_poly"].values()))} : ℤ) * h',
        ]
    else:
        prop = f'∀ x y z : ℤ, ({eq_str} = 0) → (x ≠ 0) → (y ≠ 0) → (z ≠ 0) → False'
        intro_lines = [
            'intro x y z heq hx0 hy0 hz0',
            'have hnz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hy0) hz0',
        ]

    # Establish `A * (x^4 - y^4) = B * z^4`.
    # Check sign of `eq_poly` at `vx^4`:
    c_vx4 = parsed['eq_poly'][((vx, 4),)]
    sign_mult = 1 if c_vx4 > 0 else -1
    b_lim = isqrt(isqrt(B)) + 1
    k_AB = max([1] + [valuation(A, p) for p in all_ps] + [valuation(B, p) for p in all_ps])
    hq_names = [f'hq_{p}' for p in all_ps]
    e2A, e2B = valuation(A, 2), valuation(B, 2)
    h2_mod_pf = (
        f'(by have hAf : ({A} : ℤ).natAbs.factorization 2 = {e2A} := {_fact_eq_term(A, 2)}; '
        f'have hBf : ({B} : ℤ).natAbs.factorization 2 = {e2B} := {_fact_eq_term(B, 2)}; '
        f'rw [hAf, hBf]; try decide)'
    )
    L = intro_lines + [
        f'have hstd : ({A} : ℤ) * (x ^ 4 - y ^ 4) = ({B} : ℤ) * z ^ 4 := by',
        f'  apply mul_left_cancel₀ (by norm_num : ({g} : ℤ) ≠ 0)',
        f'  linear_combination ({sign_mult} : ℤ) * heq',
        f'have hBfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ ({B} : ℤ) := by',
        '  intro p hp h4',
        f'  have h4n : p ^ 4 ∣ {B} := by exact_mod_cast h4',
        f'  have hle : p ^ 4 ≤ {B} := Nat.le_of_dvd (by norm_num) h4n',
        f'  have hlt : p < {b_lim} := by',
        '    by_contra hge',
        f'    have : {b_lim} ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4',
        '    omega',
        '  interval_cases p <;> first | exact absurd hp (by decide) | norm_num at h4n',
        f'obtain ⟨x\', y\', z\', hcop, hnz\', h1, h2, heq\'⟩ := Adynatos.Descent2.strip_gcd '
        f'(by norm_num : (0 : ℤ) < {A}) (by norm_num : (0 : ℤ) < {B}) hBfree x y z hnz hstd',
        'have hz\' : z\' ≠ 0 := right_ne_zero_of_mul hnz\'',
        f'obtain ⟨d1, d2, d3, u, v, w, hd1, hd2, hd3, hu, hv, hw, _, _, _, hcov, hprod, '
        f'hf1, hf2, hf3, hodd_cop, h3mod4, hpar⟩ := Adynatos.Descent2.covering_decomp '
        f'(by norm_num : (0 : ℤ) < {A}) (by norm_num : (0 : ℤ) < {B}) hcop hnz\' h1 h2 heq\'',
        # Helper lemma: any prime `q` not in `[2] + odd_ps` has 0 valuation in `d1, d2, d3`.
        'have hno_other : ∀ q : ℕ, q.Prime → ' + ''.join(f'q ≠ {p} → ' for p in all_ps) +
        'd1.natAbs.factorization q = 0 ∧ d2.natAbs.factorization q = 0 ∧ d3.natAbs.factorization q = 0 := by',
        '  intro q hq ' + ' '.join(hq_names),
        f'  have hAq : ({A} : ℕ).factorization q = 0 := {_dvd_prod_zero_term(A, all_ps, k_AB, hq_names)}',
        f'  have hBq : ({B} : ℕ).factorization q = 0 := {_dvd_prod_zero_term(B, all_ps, k_AB, hq_names)}',
        '  have hv := Adynatos.Descent2.odd_prime_val (p := q) (r := 0) (by norm_num) (by norm_num) '
        'hd1 hd2 hd3 hu hv hw hz\' hprod hf1 hf2 hf3 (hodd_cop q hq hq_2) hq (by decide) '
        f'(by rw [show ({A} : ℤ).natAbs = {A} from rfl, show ({B} : ℤ).natAbs = {B} from rfl, hAq, hBq])',
        '  rcases hv with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩',
        '  · exact h',
        '  · exact (h0 rfl).elim',
        '  · exact (h0 rfl).elim',
        '  · exact (h0 rfl).elim',
        'rcases hpar with ⟨hd1_o, hd2_o, hd3_o, hu_odd, hv_odd, hw_odd⟩ | ⟨hd3_2, hw_odd, hbo⟩',
    ]

    # Branch 1: odd-even
    L += [
        '· have hv_d1_2 : d1.natAbs.factorization 2 = 0 := Adynatos.Descent2.val_two_of_odd hd1_o',
        '  have hv_d2_2 : d2.natAbs.factorization 2 = 0 := Adynatos.Descent2.val_two_of_odd hd2_o',
        '  have hv_d3_2 : d3.natAbs.factorization 2 = 0 := Adynatos.Descent2.val_two_of_odd hd3_o',
    ]
    if plan['odd_even']['kind'] == 'dead_two_odd_even':
        L += [
            '  exact Adynatos.Descent2.val_two_odd_even_absurd (by norm_num) (by norm_num) '
            f'hd1 hd2 hd3 hu hv hw hz\' hprod hv_d1_2 hv_d2_2 hv_d3_2 {h2_mod_pf}',
        ]
    else:
        L += _emit_odd_tree(plan['odd_even'], '  ', odd_ps, A, B, (0, 0, 0), True, True, True)

    # Branch 2: both-odd
    e_other = plan['e_other']
    L += [
        '· have hv_d3_2 : d3.natAbs.factorization 2 = 1 := Adynatos.Descent2.val_two_of_mod4_two hd3 hd3_2',
        '  rcases hbo with ⟨hd1_2, hu_odd, h4_other⟩ | ⟨hd2_2, hv_odd, h4_other⟩',
        '  · have hv_d1_2 : d1.natAbs.factorization 2 = 1 := Adynatos.Descent2.val_two_of_mod4_two hd1 hd1_2',
        f'    have hv_d2_2 : d2.natAbs.factorization 2 = {e_other} := Adynatos.Descent2.val_two_other '
        f'(e := {e_other}) (by norm_num) (by norm_num) hd1 hd2 hd3 hu hv hw hz\' hprod hf2 hv_d1_2 hv_d3_2 '
        f'(by decide) {h2_mod_pf}',
    ]
    L += _emit_odd_tree(plan['both_odd_1'], '    ', odd_ps, A, B, (1, e_other, 1), True, False, True)
    L += [
        '  · have hv_d2_2 : d2.natAbs.factorization 2 = 1 := Adynatos.Descent2.val_two_of_mod4_two hd2 hd2_2',
        f'    have hv_d1_2 : d1.natAbs.factorization 2 = {e_other} := Adynatos.Descent2.val_two_other '
        f'(A := {A}) (B := {B}) (e := {e_other}) (by norm_num) (by norm_num) hd2 hd1 hd3 hv hu hw hz\' '
        f'(by linear_combination hprod) hf1 hv_d2_2 hv_d3_2 '
        f'(by decide) {h2_mod_pf}',
    ]
    L += _emit_odd_tree(plan['both_odd_2'], '    ', odd_ps, A, B, (e_other, 1, 1), False, True, True)
    return prop, '\n'.join(L)
