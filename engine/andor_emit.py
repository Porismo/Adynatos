"""Lean proof emission for full-context AND/OR proof trees (`andor.py`)."""
import algebraic_cert
import lrat
import poly as sp


def _poly_to_residue_form(p, var_pos):
    """Translate sparse polynomial `p` into an `Adynatos.Residues.Form ℤ` expression."""
    if not p:
        return '.lit 0'
    terms = []
    for mono, c in sorted(p.items()):
        parts = [f'.lit ({c} : ℤ)'] if (c != 1 or not mono) else []
        for v, e in mono:
            vt = f'.var {var_pos[v]}'
            parts.append(vt if e == 1 else f'.pow ({vt}) {e}')
        t = parts[0]
        for nxt in parts[1:]:
            t = f'.mul ({t}) ({nxt})'
        terms.append(t)
    acc = terms[0]
    for nxt in terms[1:]:
        acc = f'.add ({acc}) ({nxt})'
    return acc


def _emit_andor_node(node, ctx, vnames, eq_hs, ineq_hs, diseq_hs, disj_hs, pad, uid):
    """Emit Lean tactic lines closing `False` from the current context hypotheses."""
    kind = node['kind']

    if kind == 'const_eq':
        hn = eq_hs[node['idx']]
        return [f'{pad}exact Adynatos.AlgebraicCert.nullstellensatz_unsat (by norm_num : ({node["val"]} : ℤ) ≠ 0) {hn}']
    if kind == 'const_ineq':
        hn = ineq_hs[node['idx']]
        return [f'{pad}linarith only [{hn}]']
    if kind == 'const_diseq':
        hn = diseq_hs[node['idx']]
        return [f'{pad}exact {hn} rfl']
    if kind == 'const_disj':
        hn = disj_hs[node['idx']]
        return [f'{pad}exact {hn}']

    if kind == 'mod_eq':
        hn = eq_hs[node['idx']]
        mod = node['mod']
        vs = node['vars']
        var_pos = {v: i for i, v in enumerate(vs)}
        form_s = _poly_to_residue_form(node['poly'], var_pos)
        xs_s = '[' + ', '.join(vnames[v] for v in vs) + ']'
        return [
            f'{pad}exact Adynatos.Residues.rejectShared {mod} ({form_s}) (.lit 0) {xs_s} '
            f'(by decide) '
            f'(by change Adynatos.Residues.allApart {mod} ({form_s}) (.lit 0) {len(vs)} [] = true; decide +kernel) '
            f'(by simp only [Adynatos.Residues.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; linear_combination {hn})',
        ]

    if kind == 'algebraic_leaf':
        # Inline proof using `algebraic_cert.emit` as a local `have`!
        p = node['plan']
        sub_prop, sub_proof = algebraic_cert.emit(None, None, p)
        tag = uid[0]
        uid[0] += 1
        # Map the sub-lemma's arguments (variables + used eqs + used ineqs) from current scope!
        sub_vars = p['vars_list']
        # Determine used eqs/ineqs identically to `algebraic_cert.emit`:
        sk = p['kind']
        used_eqs, used_ineqs = [], []
        if sk == 'ilp':
            used_eqs, used_ineqs = list(p['eq_indices']), list(p['ineq_indices'])
        elif sk == 'sos_direct':
            if p['source_kind'] == 'eq':
                used_eqs = [p['source_idx']]
            else:
                used_ineqs = [p['source_idx']]
        elif sk == 'sos_ilp':
            eq_set = set(p['ilp']['eq_indices'])
            ineq_set = {idx for idx in p['ilp']['ineq_indices'] if idx < p['base_ineq_count']}
            for d in p['derived']:
                if d['source_kind'] == 'eq':
                    eq_set.add(d['source_idx'])
                else:
                    ineq_set.add(d['source_idx'])
            used_eqs, used_ineqs = sorted(eq_set), sorted(ineq_set)
        elif sk in ('nullstellensatz', 'nullstellensatz_mod'):
            used_eqs = [i for i, q in zip(p['eq_indices'], p['cofactors']) if q] or list(p['eq_indices'])
        call_args = [vnames[v] for v in sub_vars] + [eq_hs[i] for i in used_eqs] + [ineq_hs[j] for j in used_ineqs]
        L = [f'{pad}have hleaf_{tag} : {sub_prop} := by']
        L += [f'{pad}  {ln}' for ln in sub_proof.splitlines()]
        L.append(f'{pad}exact hleaf_{tag} ' + ' '.join(call_args))
        return L

    if kind == 'lrat_leaf':
        p = node['plan']
        sub_prop, sub_proof = lrat.emit(None, None, p)
        tag = uid[0]
        uid[0] += 1
        # Collect used hyps identically to `lrat.emit`:
        domains = p['domains']
        used_eqs, used_ineqs, used_diseqs, used_disjs = set(), set(), set(), set()
        for v in p['vars_list']:
            dom = domains[v]
            if dom['kind'] == 'disj':
                used_disjs.add(dom['disj_idx'])
            elif dom['kind'] == 'box':
                used_ineqs.add(dom['lo_idx'])
                used_ineqs.add(dom['hi_idx'])
            elif dom['kind'] == 'sos_box':
                sb = dom['sos']
                if sb['source_kind'] == 'eq':
                    used_eqs.add(sb['source_idx'])
                else:
                    used_ineqs.add(sb['source_idx'])
        for j in p['clause_just']:
            if j[0] == 'eq':
                used_eqs.add(j[1])
            elif j[0] == 'ineq':
                used_ineqs.add(j[1])
            elif j[0] == 'diseq':
                used_diseqs.add(j[1])
        call_args = (
            [vnames[v] for v in p['vars_list']]
            + [eq_hs[i] for i in sorted(used_eqs)]
            + [ineq_hs[j] for j in sorted(used_ineqs)]
            + [diseq_hs[k] for k in sorted(used_diseqs)]
            + [disj_hs[d] for d in sorted(used_disjs)]
        )
        L = [f'{pad}have hleaf_{tag} : {sub_prop} := by']
        L += [f'{pad}  {ln}' for ln in sub_proof.splitlines()]
        L.append(f'{pad}exact hleaf_{tag} ' + ' '.join(call_args))
        return L

    if kind == 'registry_leaf':
        seed = node['seed']
        hn = eq_hs[node['eq_idx']]
        args_s = ' '.join(vnames[v] for v in seed['args'])
        return [f'{pad}exact {seed["name"]} {args_s} (by first | linear_combination {hn} | linear_combination -({hn}))']

    # Zero-copy hypothesis transport: reuse parent hypothesis handles directly whenever
    # a constraint is syntactically unchanged and has no content division!
    def transport_hyps_safe(child_ctx, ch_vnames, hsub_name, drop_disj=None, content_divs=None, extra_eq_hs=(), extra_ineq_hs=()):
        tag = uid[0]
        uid[0] += 1
        lines = []
        new_eq_hs = []
        c_idx = 0
        for idx_new, (e_new, src) in enumerate(zip(child_ctx['eqs'], child_ctx['eq_src'])):
            if src == -1:
                new_eq_hs.append(extra_eq_hs[c_idx])
                c_idx += 1
                continue
            g = content_divs[idx_new] if content_divs else 1
            if g == 1 and e_new == ctx['eqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(e_new))):
                new_eq_hs.append(eq_hs[src])
                continue
            en = f'he_{tag}_{idx_new}'
            e_str = sp.to_lean(e_new, ch_vnames)
            if g > 1:
                lines += [
                    f'{pad}have {en} : {e_str} = 0 := by',
                    f'{pad}  apply mul_left_cancel₀ (by norm_num : ({g} : ℤ) ≠ 0)',
                    f'{pad}  have h0 : ({g} : ℤ) * ({e_str}) = {sp.to_lean(ctx["eqs"][src], vnames)} := by '
                    + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                    f'{pad}  rw [h0, {eq_hs[src]}, mul_zero]',
                ]
            else:
                lines += [
                    f'{pad}have {en} : {e_str} = 0 := by',
                    f'{pad}  have h0 : {e_str} = {sp.to_lean(ctx["eqs"][src], vnames)} := by '
                    + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                    f'{pad}  rw [h0, {eq_hs[src]}]',
                ]
            new_eq_hs.append(en)
        new_ineq_hs = []
        ci_idx = 0
        for idx_new, (g_new, src) in enumerate(zip(child_ctx['ineqs'], child_ctx['ineq_src'])):
            if src == -1:
                new_ineq_hs.append(extra_ineq_hs[ci_idx])
                ci_idx += 1
                continue
            if g_new == ctx['ineqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(g_new))):
                new_ineq_hs.append(ineq_hs[src])
                continue
            gn = f'hi_{tag}_{idx_new}'
            g_str = sp.to_lean(g_new, ch_vnames)
            lines += [
                f'{pad}have {gn} : (0 : ℤ) ≤ {g_str} := by',
                f'{pad}  have h0 : {g_str} = {sp.to_lean(ctx["ineqs"][src], vnames)} := by '
                + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                f'{pad}  rw [h0]; exact {ineq_hs[src]}',
            ]
            new_ineq_hs.append(gn)
        new_diseq_hs = []
        for idx_new, (d_new, src) in enumerate(zip(child_ctx['diseqs'], child_ctx['diseq_src'])):
            if d_new == ctx['diseqs'][src] and (not hsub_name or ch_vnames is vnames or all(ch_vnames.get(v) == vnames.get(v) for v in sp.variables(d_new))):
                new_diseq_hs.append(diseq_hs[src])
                continue
            dn = f'hd_{tag}_{idx_new}'
            d_str = sp.to_lean(d_new, ch_vnames)
            lines += [
                f'{pad}have {dn} : {d_str} ≠ 0 := by',
                f'{pad}  have h0 : {d_str} = {sp.to_lean(ctx["diseqs"][src], vnames)} := by '
                + (f'rw [{hsub_name}]; ring' if hsub_name else 'ring'),
                f'{pad}  rw [h0]; exact {diseq_hs[src]}',
            ]
            new_diseq_hs.append(dn)
        new_disj_hs = [h for idx, h in enumerate(disj_hs)
                       if idx != drop_disj and ctx['disjs'][idx]['var'] in child_ctx['vars']]
        return lines, new_eq_hs, new_ineq_hs, new_diseq_hs, new_disj_hs

    if kind == 'eliminate':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        expr_s = sp.to_lean(node['expr'], vnames)
        hsub = f'helim_{tag}'
        L = [f'{pad}have {hsub} : {vn} = {expr_s} := by linear_combination ({node["sign"]} : ℤ) * {eq_hs[node["eq_idx"]]}']
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'translate':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        un = f'u_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = un
        hsub = f'htr_{tag}'
        L = [
            f'{pad}set {un} : ℤ := {vn} + ({node["shift"]} : ℤ)',
            f'{pad}have {hsub} : {vn} = {un} - ({node["shift"]} : ℤ) := by omega',
        ]
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], ch_vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'shear':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        on = vnames[node['other']]
        un = f'u_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = un
        hsub = f'hsh_{tag}'
        L = [
            f'{pad}set {un} : ℤ := {vn} + ({node["k"]} : ℤ) * {on}',
            f'{pad}have {hsub} : {vn} = {un} - ({node["k"]} : ℤ) * {on} := by ring',
        ]
        tlines, neq, nin, ndi, ndj = transport_hyps_safe(node['child_ctx'], ch_vnames, hsub)
        return L + tlines + _emit_andor_node(node['child'], node['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad, uid)

    if kind == 'split_disj':
        tag = uid[0]
        uid[0] += 1
        hdj = disj_hs[node['disj_idx']]
        hs_br = [f'hdj_{tag}_{k}' for k in range(len(node['children']))]
        L = [f'{pad}rcases {hdj} with ' + ' | '.join(hs_br)]
        for k, ch in enumerate(node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, hs_br[k], drop_disj=node['disj_idx'])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_product':
        tag = uid[0]
        uid[0] += 1
        f1_s = sp.to_lean(node['F1'], vnames)
        f2_s = sp.to_lean(node['F2'], vnames)
        he = eq_hs[node['eq_idx']]
        hf1, hf2 = f'hfac1_{tag}', f'hfac2_{tag}'
        L = [
            f'{pad}have hprod_{tag} : ({f1_s}) * ({f2_s}) = 0 := by linear_combination {he}',
            f'{pad}rcases mul_eq_zero.mp hprod_{tag} with {hf1} | {hf2}',
        ]
        for hf, ch in zip((hf1, hf2), node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_eq_hs=(hf,))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_divisor':
        tag = uid[0]
        uid[0] += 1
        l1_s = sp.to_lean(node['L1'], vnames)
        l2_s = sp.to_lean(node['L2'], vnames)
        C = node['C']
        divs = node['divs']
        he = eq_hs[node['eq_idx']]
        ds_s = '[' + ', '.join(f'({d} : ℤ)' for d in divs) + ']'
        hs_br = [f'hdiv_{tag}_{k}' for k in range(len(divs))]
        L = [
            f'{pad}have hmul_{tag} : ({l1_s}) * ({l2_s}) = ({C} : ℤ) := by linear_combination {he}',
            f'{pad}have hdivs_{tag} := Adynatos.AlgebraicCert.divisors_of_mul_eq (ds := {ds_s}) (by norm_num) hmul_{tag} (by decide +kernel)',
            f'{pad}simp only [List.mem_cons, List.not_mem_nil, or_false] at hdivs_{tag}',
            f'{pad}rcases hdivs_{tag} with ' + ' | '.join(hs_br),
        ]
        for k, ch in enumerate(node['children']):
            d, q = ch['div'], ch['quot']
            e1_s = sp.to_lean(sp.sub(node['L1'], sp.const(d)), vnames)
            e2_s = sp.to_lean(sp.sub(node['L2'], sp.const(q)), vnames)
            he1, he2 = f'hdl1_{tag}_{k}', f'hdl2_{tag}_{k}'
            L += [
                f'{pad}· have {he1} : {e1_s} = 0 := by omega',
                f'{pad}  have {he2} : {e2_s} = 0 := by',
                f'{pad}    have : ({d} : ℤ) * ({l2_s}) = ({C} : ℤ) := by rw [← {hs_br[k]}]; exact hmul_{tag}',
                f'{pad}    omega',
            ]
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_eq_hs=(he1, he2))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_interval':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        dom = node['dom']
        vals = dom['vals']
        alts = ' ∨ '.join(f'{vn} = ({val} : ℤ)' for val in vals)
        hs_br = [f'hiv_{tag}_{k}' for k in range(len(vals))]
        L = []
        if dom['kind'] == 'sos_box':
            sb = dom['sos']
            a, B_av, B, M, K = sb['a'], sb['B_av'], sb['bound'], sb['M'], sb['K']
            S_expr = algebraic_cert._emit_sq_sum(sb['squares'], vnames)
            if sb['source_kind'] == 'eq':
                hn = eq_hs[sb['source_idx']]
                L += [
                    f'{pad}have hbox_{tag} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'{pad}  have hS : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'{pad}  have hid : (({a} : ℤ) * {vn}) ^ 2 + ({S_expr}) = ({M} : ℤ) := by linear_combination ({K * sb["sign"]} : ℤ) * {hn}',
                    f'{pad}  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    f'{pad}  omega',
                ]
            else:
                hn = ineq_hs[sb['source_idx']]
                g_str = sp.to_lean(ctx['ineqs'][sb['source_idx']], vnames)
                L += [
                    f'{pad}have hbox_{tag} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'{pad}  have hS : (0 : ℤ) ≤ ({K} : ℤ) * ({g_str}) + ({S_expr}) := by',
                    f'{pad}    have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'{pad}    linarith only [{hn}, hsq]',
                    f'{pad}  have hid : (({a} : ℤ) * {vn}) ^ 2 + (({K} : ℤ) * ({g_str}) + ({S_expr})) = ({M} : ℤ) := by ring',
                    f'{pad}  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    f'{pad}  omega',
                ]
        L += [
            f'{pad}have hmem_{tag} : {alts} := by omega',
            f'{pad}rcases hmem_{tag} with ' + ' | '.join(hs_br),
        ]
        for k, ch in enumerate(node['children']):
            L.append(f'{pad}·')
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, hs_br[k])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_sign':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        h0, hp, hn = f'hsgn0_{tag}', f'hsgnp_{tag}', f'hsgnn_{tag}'
        pos_s = sp.to_lean(sp.sub(sp.var(node['var']), sp.const(1)), vnames)
        neg_s = sp.to_lean(sp.sub(sp.neg(sp.var(node['var'])), sp.const(1)), vnames)
        L = [f'{pad}rcases Adynatos.AlgebraicCert.split_sign {vn} with {h0} | {hp} | {hn}']
        for idx_s, ch in enumerate(node['children']):
            if idx_s == 0:
                L.append(f'{pad}·')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, h0)
            elif idx_s == 1:
                hp_norm = f'hsgnpn_{tag}'
                L.append(f'{pad}· have {hp_norm} : (0 : ℤ) ≤ {pos_s} := by linarith only [{hp}]')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_ineq_hs=(hp_norm,))
            else:
                hn_norm = f'hsgnnn_{tag}'
                L.append(f'{pad}· have {hn_norm} : (0 : ℤ) ≤ {neg_s} := by linarith only [{hn}]')
                tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], vnames, None, extra_ineq_hs=(hn_norm,))
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    if kind == 'split_residue':
        tag = uid[0]
        uid[0] += 1
        vn = vnames[node['var']]
        qn = f'q_{tag}'
        ch_vnames = dict(vnames)
        ch_vnames[node['new_var']] = qn
        L = [f'{pad}rcases Int.emod_two_eq_zero_or_one {vn} with hrem_{tag} | hrem_{tag}']
        for ch in node['children']:
            r = ch['rem']
            hsub = f'hres_{tag}_{r}'
            L += [
                f'{pad}· obtain ⟨{qn}, {hsub}⟩ : ∃ {qn} : ℤ, {vn} = 2 * {qn} + ({r} : ℤ) := ⟨{vn} / 2, by omega⟩',
            ]
            tlines, neq, nin, ndi, ndj = transport_hyps_safe(ch['child_ctx'], ch_vnames, hsub,
                                                             content_divs=ch['content_divs'])
            L += [f'  {ln}' for ln in tlines]
            L += _emit_andor_node(ch['child'], ch['child_ctx'], ch_vnames, neq, nin, ndi, ndj, pad + '  ', uid)
        return L

    raise ValueError(f'unknown AND/OR node kind {kind!r}')


def emit_context(plan):
    """Emit `(prop_str, proof_str)` for a full-context AND/OR proof tree."""
    ctx = plan['root_ctx']
    vars_list = ctx['vars']
    vnames = {v: f'x{i}' for i, v in enumerate(vars_list)}
    hyps = []
    eq_hs, ineq_hs, diseq_hs, disj_hs = [], [], [], []
    for i, e in enumerate(ctx['eqs']):
        hyps.append(f'({sp.to_lean(e, vnames)} = 0)')
        eq_hs.append(f'heq{i}')
    for j, g in enumerate(ctx['ineqs']):
        hyps.append(f'((0 : ℤ) ≤ {sp.to_lean(g, vnames)})')
        ineq_hs.append(f'hin{j}')
    for k, d in enumerate(ctx['diseqs']):
        hyps.append(f'({sp.to_lean(d, vnames)} ≠ 0)')
        diseq_hs.append(f'hneq{k}')
    for idx, dj in enumerate(ctx['disjs']):
        vn = vnames[dj['var']]
        alts = ' ∨ '.join(f'{vn} = ({c} : ℤ)' for c in dj['values'])
        hyps.append(f'({alts})')
        disj_hs.append(f'hdj{idx}')

    vdecl = ' '.join(vnames[v] for v in vars_list)
    prefix = f'∀ {vdecl} : ℤ, ' if vdecl else ''
    prop = prefix + ''.join(f'{h} → ' for h in hyps) + 'False'
    intros = [vnames[v] for v in vars_list] + eq_hs + ineq_hs + diseq_hs + disj_hs
    body = _emit_andor_node(plan['tree'], ctx, vnames, eq_hs, ineq_hs, diseq_hs, disj_hs, '', [0])
    proof = '\n'.join([f'intro {" ".join(intros)}'] + body)
    return prop, proof
