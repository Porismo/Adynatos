"""Kernel-checked SAT/LRAT refutation engine and finite-domain/CSP/bounded-int encoders.

Provides:
  - A pure-Python CDCL SAT solver with 1-UIP conflict learning, direct O(width)
    conflict-graph RUP hint extraction, backward UNSAT-core pruning, and verified
    LRAT proof generation (plus optional `cadical --lrat` auto-hook).
  - Exact Python mirror of `lean/Lrat.lean`'s `checkLrat` verifier.
  - Encoders for raw CNF, graph k-coloring, pigeonhole PHP(n, m), and bounded
    integer polynomial/inequality/disjunction systems (with unary-first Wos-Overbeek
    subsumption, UNSAT-core clause/atom compaction, and Boyer-Moore zero-`simp_all`
    Lean proof emission).
  - `discover(record)` + `emit(...)` for `theorems.py`, plus standalone CLI
    `engine/lrat.py --cases FILE --out DIR` verified by Lean + Nanoda.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import algebraic_cert
import poly

MAX_DOMAIN_SIZE = 24
MAX_TUPLE_PRODUCT = 2048
MAX_TOTAL_CLAUSES = 2500
MAX_CDCL_CONFLICTS = 15000


# ---------------------------------------------------------------------------
# Exact Python mirror of `lean/Lrat.lean`
# ---------------------------------------------------------------------------

def _scan_clause(assumps_set, clause):
    unit = None
    for lit in clause:
        if lit == 0:
            return None
        if -lit in assumps_set:
            continue
        if unit is not None:
            return None
        unit = lit
    return ('conflict',) if unit is None else ('unit', unit)


def _verify_rup_step(db, clause, hints):
    """O(|hints|) local check that `hints` proves `clause` by RUP in `db`."""
    if any(l == 0 for l in clause):
        return False
    assumps = {-l for l in clause}
    for hid in hints:
        hc = db.get(hid)
        if hc is None:
            return False
        res = _scan_clause(assumps, hc)
        if res is None:
            return False
        if res[0] == 'conflict':
            return True
        assumps.add(res[1])
    return False


def verify_lrat(clauses, steps):
    """Exact mirror of `Adynatos.Lrat.checkLrat`: returns True iff steps prove UNSAT."""
    db = {i + 1: list(c) for i, c in enumerate(clauses)}
    for step in steps:
        kind = step[0]
        if kind == 'del':
            for cid in step[1]:
                db.pop(cid, None)
        elif kind == 'add':
            cid, clause, hints = step[1], step[2], step[3]
            if not _verify_rup_step(db, clause, hints):
                return False
            if not clause:
                return True
            db[cid] = list(clause)
        else:
            return False
    return False


# ---------------------------------------------------------------------------
# Backward UNSAT-core & dead-step pruning (Wos-Overbeek / LRAT trimming)
# ---------------------------------------------------------------------------

def prune_lrat_steps(clauses, steps):
    """Drop all unreferenced learned steps and unnecessary `del` steps, keeping original
    clause IDs `1..len(clauses)` intact (safe for standalone CNF certification)."""
    num_orig = len(clauses)
    add_by_id = {}
    empty_id = None
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            add_by_id[cid] = (cl, hints)
            if not cl and empty_id is None:
                empty_id = cid
    if empty_id is None:
        return steps

    live_learned = set()
    stack = [empty_id]
    while stack:
        cid = stack.pop()
        if cid <= num_orig or cid in live_learned:
            continue
        live_learned.add(cid)
        entry = add_by_id.get(cid)
        if entry is None:
            return steps
        for hid in entry[1]:
            if hid > num_orig and hid not in live_learned:
                stack.append(hid)

    # Renumber live learned clauses contiguously starting at `num_orig + 1`.
    id_map = {i: i for i in range(1, num_orig + 1)}
    pruned = []
    nxt = num_orig + 1
    for st in steps:
        if st[0] != 'add':
            continue
        _, cid, cl, hints = st
        if cid not in live_learned:
            continue
        new_hints = [id_map[h] for h in hints]
        new_cid = nxt
        nxt += 1
        id_map[cid] = new_cid
        pruned.append(('add', new_cid, cl, new_hints))
        if not cl:
            break
    if verify_lrat(clauses, pruned):
        return pruned
    return steps


def extract_unsat_core(clauses, steps):
    """Trim BOTH unused original clauses and unused learned steps, renumbering everything
    contiguously from 1. Returns `(core_orig_indices, core_clauses, core_steps)`."""
    num_orig = len(clauses)
    add_by_id = {}
    empty_id = None
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            add_by_id[cid] = (cl, hints)
            if not cl and empty_id is None:
                empty_id = cid
    if empty_id is None:
        return list(range(num_orig)), list(clauses), list(steps)

    live_orig = set()
    live_learned = set()
    stack = [empty_id]
    while stack:
        cid = stack.pop()
        if cid <= num_orig:
            live_orig.add(cid)
            continue
        if cid in live_learned:
            continue
        live_learned.add(cid)
        entry = add_by_id.get(cid)
        if entry is None:
            return list(range(num_orig)), list(clauses), list(steps)
        for hid in entry[1]:
            if hid <= num_orig:
                live_orig.add(hid)
            elif hid not in live_learned:
                stack.append(hid)

    core_orig_ids = sorted(live_orig)
    id_map = {}
    core_clauses = []
    for new_id, old_id in enumerate(core_orig_ids, start=1):
        id_map[old_id] = new_id
        core_clauses.append(clauses[old_id - 1])

    core_steps = []
    nxt = len(core_clauses) + 1
    for st in steps:
        if st[0] != 'add':
            continue
        _, cid, cl, hints = st
        if cid not in live_learned:
            continue
        new_hints = [id_map[h] for h in hints]
        new_cid = nxt
        nxt += 1
        id_map[cid] = new_cid
        core_steps.append(('add', new_cid, cl, new_hints))
        if not cl:
            break

    if verify_lrat(core_clauses, core_steps):
        return [oid - 1 for oid in core_orig_ids], core_clauses, core_steps
    return list(range(num_orig)), list(clauses), list(steps)


# ---------------------------------------------------------------------------
# Fallback RUP hint extraction (only used if direct 1-UIP hints ever miss)
# ---------------------------------------------------------------------------

def _extract_rup_hints(db, clause):
    """Given active clause DB `{cid: [lit, ...]}` and a RUP clause `clause`,
    return minimal ordered hint IDs proving `clause` by RUP, or None."""
    assumps = {-l for l in clause}
    reason = {}   # lit -> cid that propagated it
    order = []    # propagated literals in chronological order

    counts = {}
    occ = {}
    queue = []
    for cid, c in db.items():
        if not c:
            return [cid]
        sat = False
        rem = 0
        for l in c:
            if l in assumps:
                sat = True
                break
            if -l not in assumps:
                rem += 1
        if sat:
            continue
        if rem == 0:
            return [cid]
        counts[cid] = rem
        if rem == 1:
            queue.append(cid)
        for l in c:
            if -l not in assumps:
                occ.setdefault(-l, []).append(cid)

    conflict_cid = None
    qi = 0
    while qi < len(queue):
        cid = queue[qi]
        qi += 1
        c = db[cid]
        unit = None
        sat = False
        for l in c:
            if l in assumps:
                sat = True
                break
            if -l not in assumps:
                unit = l
                break
        if sat:
            continue
        if unit is None:
            conflict_cid = cid
            break
        assumps.add(unit)
        reason[unit] = cid
        order.append(unit)
        for ncid in occ.get(unit, ()):
            if ncid not in counts:
                continue
            counts[ncid] -= 1
            if counts[ncid] == 0:
                nc = db[ncid]
                if not any(l in assumps for l in nc):
                    conflict_cid = ncid
                    break
            elif counts[ncid] == 1:
                queue.append(ncid)
        if conflict_cid is not None:
            break

    if conflict_cid is None:
        return None

    needed_lits = set()
    stack = [conflict_cid]
    seen_cids = {conflict_cid}
    while stack:
        cid = stack.pop()
        for l in db[cid]:
            nl = -l
            if nl in reason and nl not in needed_lits:
                needed_lits.add(nl)
                rcid = reason[nl]
                if rcid not in seen_cids:
                    seen_cids.add(rcid)
                    stack.append(rcid)

    hints = [reason[l] for l in order if l in needed_lits]
    hints.append(conflict_cid)
    return hints


# ---------------------------------------------------------------------------
# Pure-Python CDCL SAT Solver with direct 1-UIP LRAT proof generation
# ---------------------------------------------------------------------------

def _try_cadical_lrat(num_vars, clauses):
    """Optional external CaDiCaL LRAT hook if `cadical` is available on PATH."""
    exe = shutil.which('cadical')
    if not exe or len(clauses) < 80:
        return None
    with tempfile.TemporaryDirectory() as tmp:
        cnf_path = Path(tmp) / 'in.cnf'
        lrat_path = Path(tmp) / 'out.lrat'
        lines = [f'p cnf {num_vars} {len(clauses)}']
        for c in clauses:
            lines.append(' '.join(map(str, c)) + ' 0')
        cnf_path.write_text('\n'.join(lines) + '\n')
        res = subprocess.run(
            [exe, '-q', '--lrat', '--no-binary', str(cnf_path), str(lrat_path)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=15,
        )
        if res.returncode != 20 or not lrat_path.is_file():
            return None
        steps = []
        for raw in lrat_path.read_text().splitlines():
            toks = raw.split()
            if not toks or toks[0] == 'c':
                continue
            if len(toks) >= 2 and toks[1] == 'd':
                ids = [int(x) for x in toks[2:] if x != '0']
                if ids:
                    steps.append(('del', ids))
            else:
                cid = int(toks[0])
                nums = [int(x) for x in toks[1:]]
                z1 = nums.index(0)
                cl = nums[:z1]
                rest = nums[z1 + 1:]
                z2 = rest.index(0) if 0 in rest else len(rest)
                hints = rest[:z2]
                if any(h <= 0 for h in hints):
                    return None
                steps.append(('add', cid, cl, hints))
        if verify_lrat(clauses, steps):
            return prune_lrat_steps(clauses, steps)
    return None


def solve_cnf_lrat(num_vars, clauses, *, max_conflicts=MAX_CDCL_CONFLICTS, use_cadical=True):
    """Solve CNF with CDCL and return `('UNSAT', steps)` or `('SAT', model)` or `('UNKNOWN', None)`.

    Every `'UNSAT'` result is trimmed (`prune_lrat_steps`) and verified with `verify_lrat`.
    """
    orig_clauses = [list(dict.fromkeys(c)) for c in clauses]
    for i, c in enumerate(orig_clauses):
        if not c:
            steps = [('add', len(orig_clauses) + 1, [], [i + 1])]
            return 'UNSAT', steps

    if use_cadical:
        ext = _try_cadical_lrat(num_vars, orig_clauses)
        if ext is not None:
            return 'UNSAT', ext

    db = {}
    orig_count = len(orig_clauses)
    for i, c in enumerate(orig_clauses):
        s = set(c)
        if not any(-l in s for l in s):
            db[i + 1] = list(c)
    proof_db = {i + 1: list(c) for i, c in enumerate(orig_clauses)}
    next_id = orig_count + 1
    steps = []

    val = {}       # var (1..num_vars) -> bool
    level = {}     # var -> int decision level
    reason = {}    # var -> cid or None (decision)
    trail = []     # list of assigned literals
    trail_pos = {} # var -> index in trail
    trail_lim = [] # indices into trail where each decision level starts
    activity = {v: 0.0 for v in range(1, num_vars + 1)}
    var_inc = 1.0
    watches = {}

    def lit_val(l):
        v = val.get(abs(l))
        if v is None:
            return None
        return v if l > 0 else (not v)

    def assign(l, rcid):
        v = abs(l)
        val[v] = l > 0
        level[v] = len(trail_lim)
        reason[v] = rcid
        trail_pos[v] = len(trail)
        trail.append(l)

    def backtrack(target_lvl):
        while len(trail_lim) > target_lvl:
            lim = trail_lim.pop()
            while len(trail) > lim:
                l = trail.pop()
                v = abs(l)
                del val[v]
                del level[v]
                del reason[v]
                del trail_pos[v]

    def attach(cid, c):
        if len(c) >= 2:
            watches.setdefault(c[0], []).append(cid)
            watches.setdefault(c[1], []).append(cid)

    def lvl0_chain(seed_vars):
        """Return level-0 reason clause IDs in chronological trail order."""
        needed = set()
        stack = [v for v in seed_vars if level.get(v) == 0 and reason.get(v) is not None]
        while stack:
            v = stack.pop()
            if v in needed:
                continue
            needed.add(v)
            rcid = reason[v]
            for lit in proof_db[rcid]:
                u = abs(lit)
                if u != v and u not in needed and level.get(u) == 0 and reason.get(u) is not None:
                    stack.append(u)
        ordered = sorted(needed, key=lambda v: trail_pos[v])
        return [reason[v] for v in ordered]

    init_conflict = None
    for cid, c in list(db.items()):
        if len(c) == 1:
            lv = lit_val(c[0])
            if lv is False:
                init_conflict = cid
                break
            if lv is None:
                assign(c[0], cid)
        else:
            attach(cid, c)

    if init_conflict is not None:
        hints = list(dict.fromkeys(lvl0_chain([abs(l) for l in proof_db[init_conflict]]) + [init_conflict]))
        if not _verify_rup_step(proof_db, [], hints):
            hints = _extract_rup_hints(proof_db, [])
        if hints is not None:
            steps.append(('add', next_id, [], hints))
            pruned = prune_lrat_steps(orig_clauses, steps)
            if verify_lrat(orig_clauses, pruned):
                return 'UNSAT', pruned
        return 'UNKNOWN', None

    prop_head = 0

    def propagate():
        nonlocal prop_head
        while prop_head < len(trail):
            p = trail[prop_head]
            prop_head += 1
            false_lit = -p
            wlist = watches.get(false_lit)
            if not wlist:
                continue
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                c = db.get(cid)
                if c is None:
                    wlist[i] = wlist[-1]
                    wlist.pop()
                    continue
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                first_v = lit_val(c[0])
                if first_v is True:
                    i += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    if lit_val(c[k]) is not False:
                        c[1], c[k] = c[k], c[1]
                        watches.setdefault(c[1], []).append(cid)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        found = True
                        break
                if found:
                    continue
                if first_v is False:
                    return cid
                assign(c[0], cid)
                i += 1
        return None

    def analyze(confl_cid):
        nonlocal var_inc
        cur_lvl = len(trail_lim)
        seen = set()
        learned = [0]
        counter = 0
        c = db[confl_cid]
        idx = len(trail) - 1
        p = None
        res_cids = []
        lvl0_vars = set()
        while True:
            for l in c:
                if p is not None and l == p:
                    continue
                v = abs(l)
                if v not in seen:
                    seen.add(v)
                    activity[v] = activity.get(v, 0.0) + var_inc
                    lv = level[v]
                    if lv == cur_lvl:
                        counter += 1
                    elif lv > 0:
                        learned.append(l)
                    else:
                        lvl0_vars.add(v)
            while True:
                p = trail[idx]
                idx -= 1
                if abs(p) in seen:
                    break
            counter -= 1
            if counter == 0:
                break
            rcid = reason[abs(p)]
            res_cids.append(rcid)
            c = db[rcid]
        learned[0] = -p
        var_inc *= 1.05
        if var_inc > 1e50:
            for v in activity:
                activity[v] *= 1e-50
            var_inc *= 1e-50
        if len(learned) == 1:
            bt_lvl = 0
        else:
            best_i = 1
            bt_lvl = level[abs(learned[1])]
            for k in range(2, len(learned)):
                lv = level[abs(learned[k])]
                if lv > bt_lvl:
                    bt_lvl = lv
                    best_i = k
            learned[1], learned[best_i] = learned[best_i], learned[1]
        # Direct O(width) RUP hints: level-0 reasons, then resolved reasons in
        # forward implication order, ending with the conflict clause!
        hints = list(dict.fromkeys(lvl0_chain(lvl0_vars) + list(reversed(res_cids)) + [confl_cid]))
        return learned, bt_lvl, hints

    conflicts = 0
    learned_ids = []
    while True:
        confl = propagate()
        if confl is not None:
            conflicts += 1
            if conflicts > max_conflicts:
                return 'UNKNOWN', None
            if len(trail_lim) == 0:
                hints = list(dict.fromkeys(lvl0_chain([abs(l) for l in proof_db[confl]]) + [confl]))
                if not _verify_rup_step(proof_db, [], hints):
                    hints = _extract_rup_hints(proof_db, [])
                if hints is None:
                    return 'UNKNOWN', None
                steps.append(('add', next_id, [], hints))
                pruned = prune_lrat_steps(orig_clauses, steps)
                if verify_lrat(orig_clauses, pruned):
                    return 'UNSAT', pruned
                return 'UNKNOWN', None
            learned, bt_lvl, hints = analyze(confl)
            if not _verify_rup_step(proof_db, learned, hints):
                hints = _extract_rup_hints(proof_db, learned)
                if hints is None:
                    return 'UNKNOWN', None
            cid = next_id
            next_id += 1
            steps.append(('add', cid, list(learned), hints))
            proof_db[cid] = list(learned)
            db[cid] = list(learned)
            learned_ids.append(cid)
            backtrack(bt_lvl)
            prop_head = len(trail)
            if len(learned) == 1:
                assign(learned[0], cid)
            else:
                attach(cid, db[cid])
                assign(learned[0], cid)
            if len(learned_ids) >= 200 and len(trail_lim) == 0:
                locked = {r for r in reason.values() if r is not None}
                to_del = [lid for lid in learned_ids[:-100]
                          if lid not in locked and len(db.get(lid, ())) > 3]
                if to_del:
                    steps.append(('del', to_del))
                    for lid in to_del:
                        db.pop(lid, None)
                        proof_db.pop(lid, None)
                    learned_ids = [lid for lid in learned_ids if lid in db]
        else:
            best_v = None
            best_act = -1.0
            for v in range(1, num_vars + 1):
                if v not in val and activity[v] > best_act:
                    best_act = activity[v]
                    best_v = v
            if best_v is None:
                return 'SAT', {v: val[v] for v in range(1, num_vars + 1)}
            trail_lim.append(len(trail))
            prop_head = len(trail)
            assign(-best_v, None)


# ---------------------------------------------------------------------------
# Combinatorial Encoders (Graph k-coloring, Pigeonhole, Bounded Integer CSP)
# ---------------------------------------------------------------------------

def encode_graph_coloring(num_vertices, edges, k):
    """Encode proper k-coloring of graph (0..num_vertices-1, edges) as CNF."""
    def vid(u, c):
        return u * k + c + 1
    clauses = []
    for u in range(num_vertices):
        clauses.append([vid(u, c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-vid(u, c1), -vid(u, c2)])
    for u, v in edges:
        if u == v:
            clauses.append([])
            continue
        for c in range(k):
            clauses.append([-vid(u, c), -vid(v, c)])
    return num_vertices * k, clauses


def encode_pigeonhole(pigeons, holes):
    """Encode PHP(pigeons, holes) as CNF."""
    def vid(p, h):
        return p * holes + h + 1
    clauses = []
    for p in range(pigeons):
        clauses.append([vid(p, h) for h in range(holes)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-vid(p1, h), -vid(p2, h)])
    return pigeons * holes, clauses


# ---------------------------------------------------------------------------
# Bounded Integer Polynomial / Inequality / Disjunction -> LRAT Theorem Prover
# ---------------------------------------------------------------------------

def _extract_domains(vars_list, eqs, ineqs, disjs):
    """Infer finite integer domains `{v: dict(vals=[...], source=...)}` from:
       1. explicit `disjunctions` (`x = c1 ∨ x = c2 ∨ ...`),
       2. explicit linear box inequalities `lo <= x` and `x <= hi`,
       3. exact SOS bounding boxes from `algebraic_cert.sos_bounds`.
    """
    domains = {}
    for idx, item in enumerate(disjs):
        v = item['var']
        vals = sorted(set(item['values']))
        if 1 <= len(vals) <= MAX_DOMAIN_SIZE:
            domains[v] = dict(vals=vals, kind='disj', disj_idx=idx)

    lows = {}
    highs = {}
    for j, g in enumerate(ineqs):
        if not poly.is_linear(g):
            continue
        coeffs, c0 = poly.linear_parts(g)
        if len(coeffs) != 1:
            continue
        v, a = next(iter(coeffs.items()))
        if a > 0:
            lo = (-c0 + a - 1) // a
            if v not in lows or lo > lows[v][0]:
                lows[v] = (lo, j)
        elif a < 0:
            hi = c0 // (-a)
            if v not in highs or hi < highs[v][0]:
                highs[v] = (hi, j)
    for v in vars_list:
        if v in lows and v in highs:
            lo, lo_idx = lows[v]
            hi, hi_idx = highs[v]
            if lo <= hi and (hi - lo + 1) <= MAX_DOMAIN_SIZE:
                vals = list(range(lo, hi + 1))
                if v not in domains or len(vals) < len(domains[v]['vals']):
                    domains[v] = dict(vals=vals, kind='box', lo=lo, hi=hi,
                                      lo_idx=lo_idx, hi_idx=hi_idx)

    missing = [v for v in vars_list if v not in domains]
    if missing:
        sb = algebraic_cert.sos_bounds(eqs, ineqs)
        for v in missing:
            info = sb.get(v)
            if info is not None and (2 * info['bound'] + 1) <= MAX_DOMAIN_SIZE:
                B = info['bound']
                domains[v] = dict(vals=list(range(-B, B + 1)), kind='sos_box',
                                  lo=-B, hi=B, sos=info)

    return domains


def _parse_full_record(record):
    eqs = []
    for t in record.get('polynomials', ()):
        try:
            eqs.append(poly.from_tree(t))
        except ValueError:
            continue
    ineqs = []
    for item in record.get('inequalities', ()):
        try:
            p = poly.from_tree(item['poly'])
        except ValueError:
            continue
        if item.get('strict'):
            p = poly.sub(p, poly.const(1))
        ineqs.append(p)
    diseqs = []
    for item in record.get('disequalities', ()):
        try:
            diseqs.append(poly.from_tree(item['poly']))
        except ValueError:
            continue
    disjs = list(record.get('disjunctions', ()))
    all_vars = sorted({
        *(v for p in eqs + ineqs + diseqs for v in poly.variables(p)),
        *(d['var'] for d in disjs),
    })
    return all_vars, eqs, ineqs, diseqs, disjs


def _compact_atoms(clauses, steps, atom_id):
    """Renumber SAT variable IDs occurring in `clauses` contiguously to `1..K`."""
    used_atoms = sorted({abs(l) for c in clauses for l in c})
    remap = {old: new for new, old in enumerate(used_atoms, start=1)}
    def _map_cl(cl):
        return [remap[l] if l > 0 else -remap[-l] for l in cl]
    new_clauses = [_map_cl(c) for c in clauses]
    new_steps = []
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            new_steps.append(('add', cid, _map_cl(cl), hints))
        else:
            new_steps.append(st)
    new_atom_id = {k: remap[v] for k, v in atom_id.items() if v in remap}
    return new_clauses, new_steps, new_atom_id, len(used_atoms)


def discover_bounded(vars_list, eqs, ineqs, diseqs=(), disjs=()):
    """Encode a finite-domain integer constraint system into CNF and prove UNSAT via LRAT.

    Applies unary-first Wos-Overbeek subsumption before solving, and backward UNSAT-core
    clause + atom compaction after solving so the Lean proof only certifies core clauses.
    """
    if not vars_list:
        return None
    domains = _extract_domains(vars_list, eqs, ineqs, disjs)
    if not all(v in domains for v in vars_list):
        return None

    atom_id = {}
    nxt = 1
    for v in vars_list:
        for a in domains[v]['vals']:
            atom_id[(v, a)] = nxt
            nxt += 1
    num_vars = nxt - 1

    clauses = []
    clause_just = []

    # 1. Domain clauses: at-least-one and pairwise at-most-one.
    for v in vars_list:
        vals = domains[v]['vals']
        clauses.append([atom_id[(v, a)] for a in vals])
        clause_just.append(('domain', v))
        for i in range(len(vals)):
            for j in range(i + 1, len(vals)):
                clauses.append([-atom_id[(v, vals[i])], -atom_id[(v, vals[j])]])
                clause_just.append(('amo', v, vals[i], vals[j]))

    # 2. Constraint clauses sorted by arity (unary first) with unary subsumption!
    constraints = []
    for i, e in enumerate(eqs):
        constraints.append(('eq', i, e, lambda val: val == 0))
    for j, g in enumerate(ineqs):
        constraints.append(('ineq', j, g, lambda val: val >= 0))
    for k, d in enumerate(diseqs):
        constraints.append(('diseq', k, d, lambda val: val != 0))
    constraints.sort(key=lambda item: len([v for v in poly.variables(item[2]) if v in domains]))

    forbidden_unary = set()
    budget_hit = False
    for kind, idx, p, pred in constraints:
        if budget_hit:
            break
        vs = [v for v in poly.variables(p) if v in domains]
        prod_sz = 1
        too_big = False
        for v in vs:
            prod_sz *= len(domains[v]['vals'])
            if prod_sz > MAX_TUPLE_PRODUCT:
                too_big = True
                break
        if too_big:
            continue
        for tup in product(*(domains[v]['vals'] for v in vs)):
            if len(vs) > 1 and any((v, a) in forbidden_unary for v, a in zip(vs, tup)):
                continue
            env = dict(zip(vs, tup))
            if not pred(poly.eval_at(p, env)):
                cl = [-atom_id[(v, a)] for v, a in zip(vs, tup)]
                clauses.append(cl)
                clause_just.append((kind, idx, list(zip(vs, tup))))
                if len(vs) == 1:
                    forbidden_unary.add((vs[0], tup[0]))
                if len(clauses) >= MAX_TOTAL_CLAUSES:
                    budget_hit = True
                    break

    status, payload = solve_cnf_lrat(num_vars, clauses)
    if status != 'UNSAT':
        return None

    # 3. Backward UNSAT-core clause pruning + SAT atom compaction!
    core_idx, core_clauses, core_steps = extract_unsat_core(clauses, payload)
    core_just = [clause_just[i] for i in core_idx]
    comp_clauses, comp_steps, comp_atom_id, comp_num_vars = _compact_atoms(
        core_clauses, core_steps, atom_id
    )
    if verify_lrat(comp_clauses, comp_steps):
        clauses, steps, atom_id, num_vars = comp_clauses, comp_steps, comp_atom_id, comp_num_vars
        clause_just = core_just
    else:
        clauses, steps = core_clauses, core_steps
        clause_just = core_just

    # Restrict `vars_list` to variables actually referenced by core clauses (preserving order).
    live_vars = sorted({v for v, _ in atom_id} | {
        j[1] for j in clause_just if j[0] in ('domain', 'amo')
    } | {
        v for j in clause_just if j[0] in ('eq', 'ineq', 'diseq') for v, _ in j[2]
    })
    if not live_vars:
        live_vars = list(vars_list)

    return dict(
        kind='lrat_bounded',
        vars_list=live_vars,
        eqs=eqs,
        ineqs=ineqs,
        diseqs=diseqs,
        disjs=disjs,
        domains=domains,
        num_vars=num_vars,
        atom_id=atom_id,
        clauses=clauses,
        clause_just=clause_just,
        steps=steps,
    )


def discover(record):
    """`theorems.py` registry entrypoint for bounded integer / finite-domain LRAT refutations."""
    vars_list, eqs, ineqs, diseqs, disjs = _parse_full_record(record)
    plan = discover_bounded(vars_list, eqs, ineqs, diseqs, disjs)
    if plan is None:
        return None
    return dict(
        method='lrat',
        poly=None,
        variables=[f'x{i}' for i in range(len(plan['vars_list']))],
        args=plan['vars_list'],
        plan=plan,
    )


def format_lrat_formula(clauses):
    return '[' + ', '.join('[' + ', '.join(str(l) for l in c) + ']' for c in clauses) + ']'


def format_lrat_steps(steps):
    parts = []
    for st in steps:
        if st[0] == 'add':
            _, cid, cl, hints = st
            cl_s = '[' + ', '.join(str(l) for l in cl) + ']'
            h_s = '[' + ', '.join(str(h) for h in hints) + ']'
            parts.append(f'.add {cid} {cl_s} {h_s}')
        else:
            ids_s = '[' + ', '.join(str(i) for i in st[1]) + ']'
            parts.append(f'.del {ids_s}')
    return '[' + ', '.join(parts) + ']'


def _emit_neg_tuple(pairs, atom_id, names, discharge_expr):
    """Build linear-size Boyer-Moore proof term for a negative-literal forbidden tuple clause."""
    n = len(pairs)
    if n == 1:
        (v, a) = pairs[0]
        return f'Adynatos.Lrat.evalClause_neg_1 (by decide) rfl (by rintro rfl; {discharge_expr})'
    if n == 2:
        return f'Adynatos.Lrat.evalClause_neg_2 (by decide) (by decide) rfl rfl (by rintro rfl rfl; {discharge_expr})'
    if n == 3:
        return f'Adynatos.Lrat.evalClause_neg_3 (by decide) (by decide) (by decide) rfl rfl rfl (by rintro rfl rfl rfl; {discharge_expr})'
    # General arity n >= 4: chain `evalClause_neg_cons` linearly (zero exponential `by_cases`).
    inner = f'(by {discharge_expr})'
    for idx in range(n - 1, -1, -1):
        h = f'hp_{idx}'
        if idx == n - 1:
            inner = f'Adynatos.Lrat.evalClause_neg_1 (by decide) rfl (fun {h} => by subst {h}; {discharge_expr})'
        else:
            inner = f'Adynatos.Lrat.evalClause_neg_cons (by decide) rfl (fun {h} => by subst {h}; exact {inner})'
    return inner


def emit(_poly, variables, plan):
    """Emit a Lean proof verified by `Adynatos.Lrat.lrat_unsat` + `decide +kernel`.

    Uses Boyer-Moore clause-satisfaction lemmas (`evalClause_pos_eq`, `evalClause_amo`,
    `evalClause_neg_1/2/3/cons`) — zero `simp_all`, zero `by_cases`.
    """
    vars_list = plan['vars_list']
    eqs = plan['eqs']
    ineqs = plan['ineqs']
    diseqs = plan['diseqs']
    disjs = plan['disjs']
    domains = plan['domains']
    clauses = plan['clauses']
    clause_just = plan['clause_just']
    steps = plan['steps']
    atom_id = plan['atom_id']

    # Collect ONLY hypotheses actually referenced by core clauses!
    used_eqs = set()
    used_ineqs = set()
    used_diseqs = set()
    used_disjs = set()
    used_dom_vars = set()
    for j in clause_just:
        kind = j[0]
        if kind == 'domain':
            v = j[1]
            used_dom_vars.add(v)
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
        elif kind == 'eq':
            used_eqs.add(j[1])
        elif kind == 'ineq':
            used_ineqs.add(j[1])
        elif kind == 'diseq':
            used_diseqs.add(j[1])

    # Include any variable occurring in any used hypothesis (e.g. a 2-var SOS box)!
    all_needed_vars = set(vars_list)
    for i in used_eqs:
        all_needed_vars.update(poly.variables(eqs[i]))
    for j in used_ineqs:
        all_needed_vars.update(poly.variables(ineqs[j]))
    for k in used_diseqs:
        all_needed_vars.update(poly.variables(diseqs[k]))
    for d in used_disjs:
        all_needed_vars.add(disjs[d]['var'])
    emit_vars = sorted(all_needed_vars)
    names = {v: f'x{i}' for i, v in enumerate(emit_vars)}

    used_eqs = sorted(used_eqs)
    used_ineqs = sorted(used_ineqs)
    used_diseqs = sorted(used_diseqs)
    used_disjs = sorted(used_disjs)
    eq_map = {orig: k for k, orig in enumerate(used_eqs)}
    ineq_map = {orig: k for k, orig in enumerate(used_ineqs)}
    diseq_map = {orig: k for k, orig in enumerate(used_diseqs)}
    disj_map = {orig: k for k, orig in enumerate(used_disjs)}

    hyps = []
    intro_names = []
    for k, orig in enumerate(used_eqs):
        hyps.append(f'({poly.to_lean(eqs[orig], names)} = 0)')
        intro_names.append(f'heq{k}')
    for k, orig in enumerate(used_ineqs):
        hyps.append(f'((0 : ℤ) ≤ {poly.to_lean(ineqs[orig], names)})')
        intro_names.append(f'hin{k}')
    for k, orig in enumerate(used_diseqs):
        hyps.append(f'({poly.to_lean(diseqs[orig], names)} ≠ 0)')
        intro_names.append(f'hneq{k}')
    for k, orig in enumerate(used_disjs):
        d = disjs[orig]
        vn = names[d['var']]
        alts = ' ∨ '.join(f'{vn} = ({c} : ℤ)' for c in d['values'])
        hyps.append(f'({alts})')
        intro_names.append(f'hdj{k}')

    vdecl = ' '.join(names[v] for v in emit_vars)
    prop = f'∀ {vdecl} : ℤ, ' + ''.join(f'{h} → ' for h in hyps) + 'False'
    lines = [f'intro {" ".join([names[v] for v in emit_vars] + intro_names)}']

    # Derive `lo ≤ xv ∧ xv ≤ hi` for any SOS-boxed variable actually used in a core domain clause.
    for v in sorted(used_dom_vars):
        dom = domains[v]
        if dom['kind'] == 'sos_box':
            sb = dom['sos']
            vn = names[v]
            a, B_av, B, M, K = sb['a'], sb['B_av'], sb['bound'], sb['M'], sb['K']
            S_expr = algebraic_cert._emit_sq_sum(sb['squares'], names)
            if sb['source_kind'] == 'eq':
                hn = f'heq{eq_map[sb["source_idx"]]}'
                lines += [
                    f'have hbox_{vn} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'  have hS : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'  have hid : (({a} : ℤ) * {vn}) ^ 2 + ({S_expr}) = ({M} : ℤ) := by',
                    f'    linear_combination ({K * sb["sign"]} : ℤ) * {hn}',
                    f'  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    '  omega',
                ]
            else:
                hn = f'hin{ineq_map[sb["source_idx"]]}'
                g_str = poly.to_lean(ineqs[sb['source_idx']], names)
                lines += [
                    f'have hbox_{vn} : (-({B} : ℤ) ≤ {vn} ∧ {vn} ≤ ({B} : ℤ)) := by',
                    f'  have hS : (0 : ℤ) ≤ ({K} : ℤ) * ({g_str}) + ({S_expr}) := by',
                    f'    have hsq : (0 : ℤ) ≤ {S_expr} := by positivity',
                    f'    linarith only [{hn}, hsq]',
                    f'  have hid : (({a} : ℤ) * {vn}) ^ 2 + (({K} : ℤ) * ({g_str}) + ({S_expr})) = ({M} : ℤ) := by ring',
                    f'  have hb := Adynatos.AlgebraicCert.sos_bound hS (by norm_num : (0 : ℤ) ≤ {B_av}) (by norm_num) hid',
                    '  omega',
                ]

    match_arms = []
    for (v, a), aid in sorted(atom_id.items(), key=lambda kv: kv[1]):
        match_arms.append(f'  | {aid} => decide ({names[v]} = ({a} : ℤ))')
    match_arms.append('  | _ => false')
    lines.append('let α : Nat → Bool := fun k => match k with')
    lines += match_arms

    lines.append(f'let f : List (List Adynatos.Lrat.Lit) := {format_lrat_formula(clauses)}')
    lines.append(f'let steps : List Adynatos.Lrat.Step := {format_lrat_steps(steps)}')
    lines.append('have hunsat : Adynatos.Lrat.checkLrat f steps = true := by decide +kernel')
    lines.append('have hsat : Adynatos.Lrat.evalFormula α f = true := by')
    lines.append('  unfold f')
    for cl, just in zip(clauses, clause_just):
        lines.append('  apply Adynatos.Lrat.evalFormula_cons')
        kind = just[0]
        if kind == 'domain':
            v = just[1]
            dom = domains[v]
            vn = names[v]
            vals = dom['vals']
            if dom['kind'] == 'disj':
                orig_vals = disjs[dom['disj_idx']]['values']
                hn = f'hdj{disj_map[dom["disj_idx"]]}'
                arms = ' | '.join(f'hd_{i}' for i in range(len(orig_vals)))
                lines.append(f'  · rcases {hn} with {arms}')
                for i, a in enumerate(orig_vals):
                    aid = atom_id[(v, a)]
                    lines.append(f'    · exact Adynatos.Lrat.evalClause_pos_eq (k := {aid}) (by decide) (by decide) rfl hd_{i}')
            else:
                alts = ' ∨ '.join(f'{vn} = ({a} : ℤ)' for a in vals)
                arms = ' | '.join(f'hd_{i}' for i in range(len(vals)))
                lines.append(f'  · have hmem : {alts} := by omega')
                lines.append(f'    rcases hmem with {arms}')
                for i, a in enumerate(vals):
                    aid = atom_id[(v, a)]
                    lines.append(f'    · exact Adynatos.Lrat.evalClause_pos_eq (k := {aid}) (by decide) (by decide) rfl hd_{i}')
        elif kind == 'amo':
            _, v, a1, a2 = just
            lines.append(f'  · exact Adynatos.Lrat.evalClause_amo (by decide) (by decide) (by decide : ({a1} : ℤ) ≠ {a2}) rfl rfl')
        else:
            _, orig_idx, pairs = just
            if kind == 'eq':
                dis = f'norm_num at heq{eq_map[orig_idx]}'
            elif kind == 'ineq':
                dis = f'norm_num at hin{ineq_map[orig_idx]}'
            else:
                dis = f'exact hneq{diseq_map[orig_idx]} (by norm_num)'
            if not pairs:
                lines.append(f'  · exfalso; {dis}')
            else:
                term = _emit_neg_tuple(pairs, atom_id, names, dis)
                lines.append(f'  · exact {term}')
    lines.append('  exact Adynatos.Lrat.evalFormula_nil α')
    lines.append('exact Adynatos.Lrat.lrat_unsat f steps hunsat α hsat')
    return prop, '\n'.join(lines)


# ---------------------------------------------------------------------------
# Standalone CLI for CNF / Graph Coloring / Pigeonhole LRAT certification
# ---------------------------------------------------------------------------

def _case_to_cnf(spec):
    kind = spec.get('kind', 'cnf')
    if kind == 'cnf':
        clauses = spec['clauses']
        num_vars = spec.get('num_vars') or max((abs(l) for c in clauses for l in c), default=0)
        return num_vars, clauses
    if kind == 'graph_coloring':
        return encode_graph_coloring(spec['vertices'], spec['edges'], spec['colors'])
    if kind == 'pigeonhole':
        return encode_pigeonhole(spec['pigeons'], spec['holes'])
    raise ValueError(f'unsupported lrat case kind {kind!r}')


def certify_cases(cases, out, *, check_lean=True):
    """Solve a dict `{name: spec}` of SAT/CSP cases and certify UNSAT proofs in Lean + Nanoda."""
    import leanpipe
    root = Path(__file__).resolve().parent.parent
    results = {}
    proved = []
    for name, spec in cases.items():
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name):
            raise ValueError(f'invalid case name {name!r}')
        num_vars, clauses = _case_to_cnf(spec)
        status, payload = solve_cnf_lrat(num_vars, clauses)
        if status == 'UNSAT':
            results[name] = dict(status='PROVED', num_vars=num_vars, clauses=clauses, steps=payload,
                                 theorem=f'AdynatosLrat_{name}')
            proved.append(name)
        elif status == 'SAT':
            results[name] = dict(status='SAT', num_vars=num_vars, model=payload)
        else:
            results[name] = dict(status='UNKNOWN', num_vars=num_vars)

    audit = dict(proved=len(proved), total=len(cases), results={
        k: {fk: fv for fk, fv in v.items() if fk not in ('clauses', 'steps')}
        for k, v in results.items()
    })
    if not check_lean:
        out.mkdir(parents=True, exist_ok=True)
        leanpipe.write_json(out / 'audit.json', audit)
        return audit

    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        src = Path(tmp)
        shutil.copyfile(root / 'lean' / 'Lrat.lean', src / 'Lrat.lean')
        lines = ['import Lrat', 'set_option maxHeartbeats 0', '']
        roots = []
        for name in proved:
            r = results[name]
            thm = r['theorem']
            roots.append(thm)
            f_str = format_lrat_formula(r['clauses'])
            s_str = format_lrat_steps(r['steps'])
            lines += [
                f'theorem {thm} : ∀ α : Nat → Bool, ¬ Adynatos.Lrat.evalFormula α {f_str} :=',
                f'  Adynatos.Lrat.lrat_unsat {f_str} {s_str} (by decide +kernel)',
                f'#print axioms {thm}',
                '',
            ]
        (src / 'Claims.lean').write_text('\n'.join(lines))
        if roots:
            rep = leanpipe.replay(src, [], roots, True, libraries=['Lrat'])
            audit.update(rep)
        else:
            audit.update(roots=[], lean='NO_CLAIMS', nanoda='NO_CLAIMS')
        leanpipe.write_json(src / 'audit.json', audit)
        leanpipe.publish(src, out)
    return audit


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cases', type=Path, required=True, help='JSON dict of CNF/CSP cases')
    ap.add_argument('--out', type=Path, required=True, help='fresh output directory')
    ap.add_argument('--no-lean', action='store_true', help='skip Lean and Nanoda certification')
    args = ap.parse_args()
    report = certify_cases(json.loads(args.cases.read_text()), args.out.resolve(),
                           check_lean=not args.no_lean)
    print(report['proved'], 'PROVED /', report['total'], 'total.')
