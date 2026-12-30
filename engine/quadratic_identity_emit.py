"""Lean proof emission for single and paired quadratic identities on cubic curves."""
import dilation
import exhaustive
import jump
from curve_forms import odd_primes

NS = 'Adynatos.QuadraticIdentity'
MEM = 'simp only [List.mem_cons, List.not_mem_nil, or_false]'


def lst(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def emit(poly, variables, plan):
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    head = f'intro {" ".join(variables)} eq'
    if not plan.get('cover'):
        return prop, '\n'.join([head] + _single(poly, plan))
    # A pair: modulo m every solution has the residue of the first H that its plan settles
    # or the residue of the second H that the second plan settles.
    xv, yv, l, m = plan['x'], plan['y'], plan['l'], plan['m']
    order = xv + yv
    expr = lambda p: dilation.expression(p, order, {v: v for v in order}) if p else '(0:ℤ)'
    form = lambda p: dilation.expression(p, order) if p else '(.lit 0)'
    L, kept = [head], []
    for name in ('first', 'second'):
        sub = plan[name]
        rs = next(loc['rs'] for loc in sub['residues']['locs'] if loc['l'] == l)
        kept.append(lst(rs))
        L += [f'have {name} : {expr(sub["H"])} % {m} ∈ {kept[-1]} → False := by', f'  intro mem{l}']
        L += ['  ' + line for line in _single(poly, sub)]
    L += [f'exact ({NS}.restrict_or {m} {form(poly)} {form(plan["first"]["H"])} {form(plan["second"]["H"])}',
          f'  {kept[0]} {kept[1]} [{xv}, {yv}] (by decide)',
          '  (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second']
    return prop, '\n'.join(L)


def _single(poly, plan):
    """The proof from one identity after the variables and the equation are introduced.
    When the residue plan names a given prime, its membership is already in scope."""
    xv, yv = plan['x'], plan['y']
    order = xv + yv
    expr = lambda p: dilation.expression(p, order, {v: v for v in order}) if p else '(0:ℤ)'
    form = lambda p: dilation.expression(p, order) if p else '(.lit 0)'
    uni = lambda p: {xv * i: c for i, c in enumerate(p) if c}
    text = lambda p: jump.expr(uni(p)) if any(p) else '0'
    d, N = plan['d'], plan['N']
    H, T, U, V = expr(plan['H']), expr(plan['T']), expr(uni(plan['U'])), expr(uni(plan['V']))
    fP, fH, fT, fU, fV = form(poly), form(plan['H']), form(plan['T']), form(uni(plan['U'])), form(uni(plan['V']))
    k = jump.expr(plan['k']) if plan['k'] else '0'
    L = [f'have iden : {H} * {T} = {U} ^ 2 + ({d}) * {V} ^ 2 := by',
         f'  linear_combination ({k}) * eq',
         f'have bez : ({N} : ℤ) = {expr(uni(plan["E"]))} * {U} + {expr(uni(plan["G"]))} * {V} := by ring',
         f'have last : ∀ p : ℕ, p.Prime → jacobiSym (-({d})) p = -1 → (p : ℤ) ∣ {H} →',
         f'    (p : ℤ) ∣ {T} → (p : ℤ) ∣ {U} → (p : ℤ) ∣ {V} → False := by',
         '  intro p hp hJ hH hT hU hV',
         f'  have hN : (p : ℤ) ∣ {N} := by',
         '    rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)',
         f'  have hl := {NS}.bounded hp hN {lst(plan["primes"])} {plan["exponent"]} (by norm_num) (by norm_num)',
         f'  {MEM} at hl' if plan['primes'] else '  simp only [List.not_mem_nil] at hl']
    if plan['primes']:
        L.append('  rcases hl with ' + ' | '.join('rfl' for _ in plan['primes']))
    for p in plan['primes']:
        if p in plan['bad']:
            L += [f'  · exact {NS}.exclude {p} {fP} {lst([fU, fV])} {lst([fH, fT])} {xv} {yv}',
                  '      (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩']
        else:
            L.append('  · norm_num at hJ')
    res = plan['residues']
    for loc in res['locs']:
        l, m = loc['l'], loc['m']
        if l != res.get('given'):
            L += [f'have mem{l} : {H} % {m} ∈ {lst(loc["rs"])} := {NS}.restrict {m}',
                  f'  {fP} {fH} {lst(loc["rs"])} [{xv}, {yv}] (by decide)',
                  '  (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq']
    if d > 0:
        L += _sign(plan, H, T, xv, yv, text, fP)
    for loc in res['locs']:
        L += _groups(H, loc)
    return L + _cases(plan)


def _groups(H, loc):
    """grp: the groups at the prime, which the kernel reads off each residue of H % m in mem.
    omega took minutes on this step when many residues remain."""
    l, c, m = loc['l'], loc['c'], loc['m']
    mods = [l ** (v + c) for v, _ in loc['groups']]
    alts = ' ∨ '.join(f'{H} % {n} = {l ** v * u}' for (v, u), n in zip(loc['groups'], mods))
    rw = ', '.join(f'← Int.emod_emod_of_dvd {H} (by norm_num : ({n}:ℤ) ∣ {m})'
                   for n in sorted(set(mods)) if n != m)
    return ([f'have grp{l} : {alts} := by'] + ([f'  rw [{rw}]'] if rw else [])
            + [f'  generalize {H} % {m} = r at mem{l} ⊢', '  revert r; decide +kernel'])


def _series(cs, t='u'):
    terms = [f'({c})' if i == 0 else f'({c})*{t}' if i == 1 else f'({c})*{t}^{i}'
             for i, c in enumerate(cs) if c]
    return '(' + (' + '.join(terms) or '0') + ')'


def _sign(plan, H, T, xv, yv, text, fP):
    s = plan['sign']
    positive = f'({NS}.norm_pos (by norm_num) (by norm_num) bez)'
    # A plan pulled back along y -> c*y completes its squares in c*y.
    wide = yv if plan.get('along', 1) == 1 else f'(({plan["along"]})*{yv})'
    if s['kind'] == 'sum_pos':
        beta = s['beta']
        kappa = s['kappa']
        out = []
        if len(beta) == 1:
            out.append(f'have hbeta : (0 : ℤ) < {beta[0]} := by norm_num')
        elif s.get('k') is None:
            out.append(f'have hbeta : (0 : ℤ) < {text(beta)} := by nlinarith [sq_nonneg (2*{beta[2]}*{xv} + ({beta[1]}))]')
        else:
            k_v = s['k']
            out += [f'have hbeta : (0 : ℤ) < {text(beta)} := by',
                    f'  rcases le_or_gt {xv} ({k_v}) with h | h <;>',
                    f'    nlinarith [sq_nonneg ({xv} - ({k_v})), sq_nonneg ({xv} - ({k_v}) - 1)]']
        out += [
            f'have hsum : (0 : ℤ) < ({kappa} : ℤ) * ({H}) + ({T}) := by linarith',
            f'have hprod_pos : (0 : ℤ) < (({kappa} : ℤ) * ({H})) * ({T}) := by',
            f'  have heq_p : (({kappa} : ℤ) * ({H})) * ({T}) = ({kappa} : ℤ) * (({H}) * ({T})) := by ring',
            f'  rw [heq_p, iden]; exact mul_pos (by norm_num) {positive}',
            f'have hkap : (0 : ℤ) < ({kappa} : ℤ) * ({H}) := {NS}.sum_pos rfl hprod_pos hsum.le',
            f'have pos : (0 : ℤ) < {H} := by nlinarith',
        ]
        return out
    if s['kind'] == 'quadratic':
        hints = [f'sq_nonneg (2*{s["q"]}*{wide} + ({text(s["B"])}))']
        if len(s['D']) == 3:
            hints.append(f'sq_nonneg (2*{s["D"][2]}*{xv} + ({s["D"][1]}))')
        return [f'have nonneg : 0 ≤ {H} := by nlinarith [{", ".join(hints)}]',
                f'have pos : 0 < {H} := {NS}.left_pos iden {positive} nonneg']
    square = f'sq_nonneg (2*{s["alpha"] ** 2}*{wide} + ({text(s["t1"])}))'
    if s['kind'] == 'fibres':
        # G >= 0 beyond each cut, by its nonnegative coefficients in the distance u from
        # the cut; no integer point lies over the x between the cuts.
        alts = [f'{xv} ≤ {s["left"]}', f'{s["right"]} ≤ {xv}'] + [f'{xv} = {x0}' for x0, _ in s['fibres']]
        out = [f'have hT : 0 ≤ {T} := by',
               f'  rcases (show {" ∨ ".join(alts)} by omega) with ' + ' | '.join('h' for _ in alts)]
        for cut, op, cs, gap in ((s['left'], '-', s['below'], f'({s["left"]}) - {xv}'),
                                 (s['right'], '+', s['above'], f'{xv} - ({s["right"]})')):
            out += [f'  · have hG : 0 ≤ {text(s["G"])} := by',
                    f'      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {xv} = ({cut}) {op} u :=',
                    f'        ⟨{gap}, by omega, by omega⟩',
                    f'      have e : 0 ≤ {_series(cs)} := by positivity',
                    '      exact e.trans_eq (by ring)',
                    f'    nlinarith [{square}, hG]']
        for x0, p in s['fibres']:
            out.append(f'  · exact ({NS}.off_fibre {p} {fP} ({x0}) {xv} {yv} (by decide) (by decide +kernel) h eq).elim')
        return out + [f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']
    if s['kind'] == 'disc':
        return _disc_sign(s, T, xv, yv, text, fP, square, wide) + [
            f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']
    out, hints = [], [square]
    G = s['G']
    if G:
        if len(G) == 1:
            out.append(f'have hG : (0:ℤ) ≤ {G[0]} := by norm_num')
        else:
            out += [f'have hG : 0 ≤ {text(G)} := by',
                    f'  rcases le_or_gt {xv} ({s["k"]}) with h | h <;>',
                    f'    nlinarith [sq_nonneg ({xv} - ({s["k"]})), sq_nonneg ({xv} - ({s["k"]}) - 1)]']
        hints.append('hG')
    return out + [f'have hT : 0 ≤ {T} := by nlinarith [{", ".join(hints)}]',
                  f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']


def _disc_sign(s, T, xv, yv, text, fP, square, wide):
    """0 <= T by the square where G >= 0, and by W >= 0 where -D > 0: -D is positive beyond
    each cut by its coefficients in the distance u from the cut, and each x between the cuts
    has G >= 0, -D > 0 or no integer point over it."""
    alts = [f'{xv} ≤ {s["left"]}', f'{s["right"]} ≤ {xv}'] + [f'{xv} = {x0}' for x0, _ in s['cases']]
    out = [f'have region : 0 ≤ {text(s["G"])} ∨ 0 < {text(s["D"])} := by',
           f'  rcases (show {" ∨ ".join(alts)} by omega) with ' + ' | '.join('h' for _ in alts)]
    for cut, op, cs, gap in ((s['left'], '-', s['below'], f'({s["left"]}) - {xv}'),
                             (s['right'], '+', s['above'], f'{xv} - ({s["right"]})')):
        out += ['  · right',
                f'    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {xv} = ({cut}) {op} u :=',
                f'      ⟨{gap}, by omega, by omega⟩',
                f'    have e : 0 < {_series(cs)} := by positivity',
                '    exact e.trans_eq (by ring)']
    for x0, how in s['cases']:
        out.append({'G': '  · subst h; left; norm_num', 'D': '  · subst h; right; norm_num'}.get(
            how, f'  · exact ({NS}.off_fibre {how} {fP} ({x0}) {xv} {yv} (by decide) (by decide +kernel) h eq).elim'))
    K = jump.expr(s['K']) if s['K'] else '0'
    return out + [f'have key : ({jump.expr(s["Fy"])}) ^ 2 * ({jump.expr(s["W"])}) = {text(s["D"])} := by',
                  f'  linear_combination ({K}) * eq',
                  f'have hT : 0 ≤ {T} := by',
                  '  rcases region with hG | hD',
                  f'  · linarith only [{square}, hG]',
                  f'  · linarith only [sq_nonneg ({s["alpha"]}*{wide} + ({text(s["s"])})), {NS}.disc_nonneg key hD]']


def _cases(plan):
    res, d = plan['residues'], plan['d']
    locs, k = res['locs'], res['k']
    strip = [2] + odd_primes(d)

    def leaf(pick, pad):
        c = next(c for c in res['combos'] if c['pick'] == pick)
        rs = lst(c['rs'])
        exp = max((v for v, _ in pick), default=0)
        if res['split']:
            symbol = f'({NS}.splits (by norm_num) (by omega) {k} {rs} (by norm_num)'
        else:
            symbol = f'({NS}.symbols {k} {rs} (by decide) (by omega)'
        return [f'{pad}obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := {NS}.witness {c["s"]} (by omega) iden',
                f'{pad}  {symbol}',
                f'{pad}    (by {MEM}; omega) (by norm_num))',
                f'{pad}exact last p hp hJ hH ({NS}.strip hp hJ hT {lst(strip)} {exp} (by norm_num) (by norm_num)',
                f'{pad}  (by norm_num)) hU hV']

    def walk(i, pick, depth):
        pad = '  ' * depth
        if i == len(locs):
            return leaf(pick, pad)
        gs = locs[i]['groups']
        if len(gs) == 1:
            return walk(i + 1, pick + [gs[0]], depth)
        lines = [f'{pad}rcases grp{locs[i]["l"]} with ' + ' | '.join(f'g{locs[i]["l"]}' for _ in gs)]
        for g in gs:
            sub = walk(i + 1, pick + [g], depth + 1)
            lines += [pad + '· ' + sub[0][len(pad) + 2:]] + sub[1:]
        return lines
    return walk(0, [], 0)
