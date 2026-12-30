"""Cubic (d ∈ {2, -2, 4, -4}) and Gauss quartic (d ∈ {2, 8}) reciprocity obstructions.

Uses `lean/Reciprocity.lean` (`Adynatos.Reciprocity.cubic_witness` and `quartic_witness`):
  - Cubic: `(u^2 - u*v + v^2) * T = c * (R^3 - d * S^3)` with `3 ∤ norm u v`, `3 ∣ v`, `2 ∤ v`.
  - Quartic: `(u^2 + v^2) * T = c * (R^4 - d * S^4)` with `Odd u`, `4 ∣ v`, `8 ∤ v`.
Bad primes dividing `c` or the constant term of `(R, S)` are excluded by explicit roots
modulo `p` (when `2` IS a cube/4th power mod `p`) or by `decide +kernel` over `ZMod p`.
"""
from itertools import combinations, product
from math import gcd

from curve_forms import factor
import exhaustive
import jump
from power_transport import exact_root
from quadratic_divisor import value

MAX_CONST_BOUND = 4096
MAX_SWEEP_P = 257


def _divide_by(poly, x, divisor):
    """Divide `poly` by `divisor` (monic of degree 2 in `x`), returning `(q, rem)`."""
    q = {}
    rem = dict(poly)
    while rem:
        t = max(rem, key=lambda m: m.count(x))
        if t.count(x) < 2:
            break
        m = t.replace(x, '', 2)
        q[m] = rem[t]
        rem = jump.add(rem, jump.multiply({m: q[m]}, divisor), -1)
    return q, rem


def _match_power_binomial(rest, deg, ds):
    """Match `-rest = c * (R^deg - d * S^deg)` for `d in ds` where one of `(R, S)` is a
    nonzero integer constant and the other is a monomial `s_coef * mono`."""
    if len(rest) != 2 or '' not in rest:
        return None
    t = next(m for m in rest if m)
    if any(t.count(v) % deg for v in set(t)):
        return None
    a = -rest['']   # coefficient of constant term in `-rest`
    b = -rest[t]    # coefficient of `t` in `-rest`, so `-rest = a + b * t`
    # We want `a + b * t = c * (R^deg - d * S^deg)` with `c > 0`:
    # Option 1: `R` constant (`a = c * R^deg`), `S` monomial (`b = -c * d * s^deg`).
    # Option 2: `S` constant (`a = -c * d * s^deg`), `R` monomial (`b = c * r^deg`).
    out = []
    for d in ds:
        # Option 1: a = c * R^deg, -b / d = c * s^deg  (so a * (-d) / b = (R/s)^deg... wait:)
        # `a = c * R^deg`, `b = -c * d * s^deg` => `d * a` and `-b` share factor `c * d`!
        g1 = gcd(abs(d * a), abs(b))
        if g1 % abs(d) == 0:
            c = g1 // abs(d)
            ra = (a // c)
            sb = (-b) // (c * d)
            if deg == 3:
                r = exact_root(abs(ra), 3)
                s = exact_root(abs(sb), 3)
                if r and s:
                    r_val = r if ra > 0 else -r
                    s_val = s if sb > 0 else -s
                    if c * abs(r_val) <= MAX_CONST_BOUND:
                        out.append(dict(d=d, c=c, R={'': r_val}, S={t[::3]: s_val},
                                        bound=c * abs(r_val), const_side='R', const_val=abs(r_val)))
            else:
                if ra > 0 and sb > 0:
                    r = exact_root(ra, 4)
                    s = exact_root(sb, 4)
                    if r and s and c * r <= MAX_CONST_BOUND:
                        out.append(dict(d=d, c=c, R={'': r}, S={t[::4]: s},
                                        bound=c * r, const_side='R', const_val=r))
        # Option 2: a = -c * d * s^deg, b = c * r^deg
        g2 = gcd(abs(a), abs(d * b))
        if g2 % abs(d) == 0:
            c = g2 // abs(d)
            sa = (-a) // (c * d)
            rb = b // c
            if deg == 3:
                s = exact_root(abs(sa), 3)
                r = exact_root(abs(rb), 3)
                if r and s:
                    r_val = r if rb > 0 else -r
                    s_val = s if sa > 0 else -s
                    if c * abs(s_val) <= MAX_CONST_BOUND:
                        out.append(dict(d=d, c=c, R={t[::3]: r_val}, S={'': s_val},
                                        bound=c * abs(s_val), const_side='S', const_val=abs(s_val)))
            else:
                if sa > 0 and rb > 0:
                    s = exact_root(sa, 4)
                    r = exact_root(rb, 4)
                    if r and s and c * s <= MAX_CONST_BOUND:
                        out.append(dict(d=d, c=c, R={t[::4]: r}, S={'': s},
                                        bound=c * s, const_side='S', const_val=s))
    return out


def _root_of_two(p, deg):
    """Return `t in 0..p-1` with `t^deg ≡ 2 (mod p)`, or None."""
    for t in range(p):
        if pow(t, deg, p) == 2 % p:
            return t
    return None


def _no_common_zero(poly, norm, vs, p):
    if p > MAX_SWEEP_P or p ** len(vs) > 65536:
        return False
    for row in product(range(p), repeat=len(vs)):
        args = dict(zip(vs, row))
        if value(poly, args) % p == 0 and value(norm, args) % p == 0:
            return False
    return True


def _check_primes(poly, norm, vs, bound, deg):
    """Verify every prime `p | bound` can be discharged in Lean; return prime-plan list or None."""
    if bound <= 0:
        return None
    try:
        fs = factor(bound, max_prime=10 ** 6) if bound > 1 else []
    except ValueError:
        return None
    ps = sorted(set(fs))
    exp = max((fs.count(p) for p in ps), default=0)
    plan_primes = []
    for p in ps:
        if deg == 3 and (p - 1) % 3 != 0:
            plan_primes.append(dict(p=p, how='nonsplit'))
            continue
        if deg == 4 and p % 4 != 1:
            plan_primes.append(dict(p=p, how='nonsplit'))
            continue
        root = _root_of_two(p, deg)
        if root is not None:
            plan_primes.append(dict(p=p, how='root', root=root))
            continue
        if _no_common_zero(poly, norm, vs, p):
            plan_primes.append(dict(p=p, how='sweep'))
            continue
        return None
    return dict(primes=ps, exponent=exp, actions=plan_primes)


def _forced_cubic(poly, vs, norm, v):
    for mod in (2, 9):
        for row in product(range(mod), repeat=len(vs)):
            args = dict(zip(vs, row))
            if value(poly, args) % mod:
                continue
            if mod == 2:
                if value(v, args) % 2 == 0:
                    return False
            else:
                if value(v, args) % 3 != 0 or value(norm, args) % 3 == 0:
                    return False
    return True


def _forced_quartic(poly, vs, u, v):
    for row in product(range(8), repeat=len(vs)):
        args = dict(zip(vs, row))
        if value(poly, args) % 8:
            continue
        if value(u, args) % 2 == 0:
            return False
        vv = value(v, args) % 8
        if vv % 4 != 0 or vv == 0:
            return False
    return True


def search_cubic(poly, vs):
    """Search for generalized cubic reciprocity obstruction `d ∈ {2, -2, 4, -4}`."""
    if not 2 <= len(vs) <= 3 or '' not in poly:
        return None
    for x, y in combinations(vs, 2):
        for sign in (-1, 1):
            norm = {x + x: 1, x + y: sign, y + y: 1}
            try:
                q, rest = _divide_by(poly, x, norm)
            except ValueError:
                continue
            if not q:
                continue
            cands = _match_power_binomial(rest, 3, (2, -2, 4, -4))
            if not cands:
                continue
            for u, v in (({x: 1}, {y: -sign}), ({y: 1}, {x: -sign}), ({x: 1}, {x: 1, y: sign})):
                if not _forced_cubic(poly, vs, norm, v):
                    continue
                for cand in cands:
                    pinfo = _check_primes(poly, norm, vs, cand['bound'], 3)
                    if pinfo is not None:
                        return dict(kind='cubic', u=u, v=v, q=q, norm=norm, pinfo=pinfo, **cand)
    return None


def search_quartic(poly, vs):
    """Search for Gauss quartic reciprocity obstruction `d ∈ {2, 8}`."""
    if not 2 <= len(vs) <= 3 or '' not in poly:
        return None
    for x, y in combinations(vs, 2):
        norm = {x + x: 1, y + y: 1}
        try:
            q, rest = _divide_by(poly, x, norm)
        except ValueError:
            continue
        if not q:
            continue
        cands = _match_power_binomial(rest, 4, (2, 8))
        if not cands:
            continue
        for u, v in (({x: 1}, {y: 1}), ({y: 1}, {x: 1})):
            if not _forced_quartic(poly, vs, u, v):
                continue
            for cand in cands:
                pinfo = _check_primes(poly, norm, vs, cand['bound'], 4)
                if pinfo is not None:
                    return dict(kind='quartic', u=u, v=v, q=q, norm=norm, pinfo=pinfo, **cand)
    return None


def search(poly, vs):
    return search_quartic(poly, vs) or search_cubic(poly, vs)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        vs = ''.join(binders.values())
        plan = search(poly, vs)
        if plan:
            return dict(method='reciprocity', poly=poly, variables=vs,
                        args=list(binders), plan=plan)
    return None


def _emit_prime_discharge(poly, variables, norm_expr, pinfo, kind, deg):
    vs = ' '.join(variables)
    ps = pinfo['primes']
    ps_s = '[' + ', '.join(map(str, ps)) + ']'
    L = [
        f'have hbound : (p : ℤ) ∣ ({pinfo_bound := None or 0}) := by',  # placeholder replaced below
    ]
    return L


def emit(poly, variables, plan):
    """Emit Lean proof verified by `Adynatos.Reciprocity.cubic_witness` or `quartic_witness`."""
    vs = ' '.join(variables)
    u = f'({jump.expr(plan["u"])})'
    v = f'({jump.expr(plan["v"])})'
    R = f'({jump.expr(plan["R"])})'
    S = f'({jump.expr(plan["S"])})'
    q = f'({jump.expr(plan["q"])})'
    c, d = plan['c'], plan['d']
    bound = plan['bound']
    pinfo = plan['pinfo']
    ps = pinfo['primes']
    ps_s = '[' + ', '.join(map(str, ps)) + ']'
    prop = f'∀ {vs} : ℤ, {exhaustive.equation(poly)} → False'

    if plan['kind'] == 'cubic':
        hd_pf = {
            2: 'Or.inl rfl',
            -2: 'Or.inr (Or.inl rfl)',
            4: 'Or.inr (Or.inr (Or.inl rfl))',
            -4: 'Or.inr (Or.inr (Or.inr rfl))',
        }[d]
        norm_str = f'Adynatos.CubeSymbol.norm {u} {v}'
        L = [
            f'intro {vs} eq',
            f'have hiden : {norm_str} * {q} = ({c} : ℤ) * ({R} ^ 3 - ({d} : ℤ) * {S} ^ 3) := by',
            '  unfold Adynatos.CubeSymbol.norm; linear_combination eq',
            f'have hmod9 : ¬ (3 : ℤ) ∣ {norm_str} ∧ (3 : ℤ) ∣ {v} := by',
            '  have he := congrArg (Int.cast : ℤ → ZMod 9) eq',
            '  push_cast at he',
            f'  have chk : ∀ {vs} : ZMod 9, {jump.expr(poly)} = 0 → 3 * ({u} ^ 2 - {u} * {v} + {v} ^ 2) ≠ 0 ∧ 3 * {v} = 0 := by decide +kernel',
            f'  have h9 := chk {vs} he',
            '  unfold Adynatos.CubeSymbol.norm',
            '  constructor',
            '  · intro h; apply h9.1; obtain ⟨k, hk⟩ := h',
            '    have hcast := congrArg (Int.cast : ℤ → ZMod 9) hk; push_cast at hcast',
            '    rw [hcast, ← mul_assoc]; exact mul_eq_zero_of_left (by decide : (3 : ZMod 9) * 3 = 0) _',
            '  · have hv0 : (3 * (' + v + ' : ZMod 9)) = 0 := h9.2',
            '    have h3 : (3 : ℤ) ∣ 3 * ' + v + ' := dvd_mul_right 3 _',
            '    have h9v : (9 : ℤ) ∣ 3 * ' + v + ' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hv0)',
            '    obtain ⟨k, hk⟩ := h9v; exact ⟨k, by omega⟩',
            f'have hodd : ¬ (2 : ℤ) ∣ {v} := by',
            '  have he := congrArg (Int.cast : ℤ → ZMod 2) eq',
            '  push_cast at he',
            f'  have chk : ∀ {vs} : ZMod 2, {jump.expr(poly)} = 0 → ({v} : ZMod 2) ≠ 0 := by decide +kernel',
            '  intro h; apply chk ' + vs + ' he',
            '  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h',
            f'obtain ⟨p, hp, hsplit, hno, hdv, hbad⟩ := Adynatos.Reciprocity.cubic_witness ({hd_pf}) hiden hmod9.1 hmod9.2 hodd',
        ]
    else:
        hd_pf = 'Or.inl rfl' if d == 2 else 'Or.inr rfl'
        norm_str = f'({u} ^ 2 + {v} ^ 2)'
        L = [
            f'intro {vs} eq',
            f'have hiden : {norm_str} * {q} = ({c} : ℤ) * ({R} ^ 4 - ({d} : ℤ) * {S} ^ 4) := by',
            '  linear_combination eq',
            f'have hmod8 : Odd {u} ∧ (4 : ℤ) ∣ {v} ∧ ¬ (8 : ℤ) ∣ {v} := by',
            '  have he := congrArg (Int.cast : ℤ → ZMod 8) eq',
            '  push_cast at he',
            f'  have chk : ∀ {vs} : ZMod 8, {jump.expr(poly)} = 0 → 4 * {u} ≠ 0 ∧ 2 * {v} = 0 ∧ ({v} : ZMod 8) ≠ 0 := by decide +kernel',
            f'  have h8 := chk {vs} he',
            '  refine ⟨?_, ?_, ?_⟩',
            '  · rcases Int.even_or_odd ' + u + ' with ⟨k, hk⟩ | ho',
            '    · exfalso; apply h8.1',
            '      have h8u : (8 : ℤ) ∣ 4 * ' + u + ' := ⟨k, by omega⟩',
            '      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8u',
            '    · exact ho',
            '  · have h8v : (8 : ℤ) ∣ 2 * ' + v + ' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; exact h8.2.1)',
            '    obtain ⟨k, hk⟩ := h8v; exact ⟨k, by omega⟩',
            '  · intro h; apply h8.2.2; simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h',
            f'obtain ⟨p, hp, hsplit, hno, hdv, hbad⟩ := Adynatos.Reciprocity.quartic_witness ({hd_pf}) hiden hmod8.1 hmod8.2.1 hmod8.2.2',
        ]

    # Bound `p` via `p ∣ bound` (since `p ∣ c` or `p ∣ const_val`!).
    const_proj = 'hRS.1' if plan['const_side'] == 'R' else 'hRS.2'
    const_signed = plan['R'][''] if plan['const_side'] == 'R' else plan['S']['']
    hcv_pf = f'dvd_neg.mp (by simpa using {const_proj})' if const_signed < 0 else f'by simpa using {const_proj}'
    L += [
        f'have hbound : (p : ℤ) ∣ ({bound} : ℤ) := by',
        '  rcases hbad with hc | hRS',
        f'  · convert dvd_mul_of_dvd_left hc ({plan["const_val"]} : ℤ) using 1; norm_num',
        f'  · have hcv : (p : ℤ) ∣ ({plan["const_val"]} : ℤ) := {hcv_pf}',
        f'    convert dvd_mul_of_dvd_right hcv ({c} : ℤ) using 1; norm_num',
        f'have hl := Adynatos.QuadraticIdentity.bounded hp hbound {ps_s} {pinfo["exponent"]} (by norm_num) (by norm_num)',
    ]
    if not ps:
        L.append('simp only [List.not_mem_nil] at hl')
        return prop, '\n'.join(L)

    L += [
        'simp only [List.mem_cons, List.not_mem_nil, or_false] at hl',
        'rcases hl with ' + ' | '.join('rfl' for _ in ps),
    ]
    for act in pinfo['actions']:
        p = act['p']
        if act['how'] == 'nonsplit':
            L.append('· omega')
        elif act['how'] == 'root':
            r = act['root']
            L.append(f'· exact hno ⟨({r} : ZMod {p}), by decide⟩')
        else:
            norm_z = f'{u} ^ 2 - {u} * {v} + {v} ^ 2' if plan['kind'] == 'cubic' else f'{u} ^ 2 + {v} ^ 2'
            L += [
                f'· have he := congrArg (Int.cast : ℤ → ZMod {p}) eq',
                f'  have hn : (({norm_z} : ℤ) : ZMod {p}) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {p}).mpr hdv',
                '  push_cast at he hn',
                f'  have chk : ∀ {vs} : ZMod {p}, {jump.expr(poly)} = 0 → {norm_z} = 0 → False := by decide +kernel',
                f'  exact chk {vs} he hn',
            ]
    return prop, '\n'.join(L)
