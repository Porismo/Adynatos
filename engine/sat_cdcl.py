"""Pure-Python CDCL SAT solver with 1-UIP learning, direct RUP hints, and LRAT verifier.

Provides an exact Python mirror of `lean/Lrat.lean` (`verify_lrat`), backward core
pruning (`prune_lrat_steps`, `extract_unsat_core`), optional `cadical --lrat` auto-hook,
and `solve_cnf_lrat`.
"""
import heapq
from pathlib import Path
import shutil
import subprocess
import tempfile

MAX_CDCL_CONFLICTS = 15000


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
    vsids_heap = [(-0.0, v) for v in range(1, num_vars + 1)]
    heapq.heapify(vsids_heap)
    saved_phase = {}
    watches = {}

    def lit_val(l):
        v = val.get(abs(l))
        if v is None:
            return None
        return v if l > 0 else (not v)

    def assign(l, rcid):
        v = abs(l)
        b = l > 0
        val[v] = b
        saved_phase[v] = b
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
                heapq.heappush(vsids_heap, (-activity[v], v))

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
                    heapq.heappush(vsids_heap, (-activity[v], v))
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
            vsids_heap.clear()
            for v in range(1, num_vars + 1):
                if v not in val:
                    vsids_heap.append((-activity[v], v))
            heapq.heapify(vsids_heap)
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
            while vsids_heap:
                neg_act, cand_v = heapq.heappop(vsids_heap)
                if cand_v in val:
                    continue
                if -neg_act != activity[cand_v]:
                    continue
                best_v = cand_v
                break
            if best_v is None:
                for v in range(1, num_vars + 1):
                    if v not in val:
                        best_v = v
                        break
            if best_v is None:
                return 'SAT', {v: val[v] for v in range(1, num_vars + 1)}
            trail_lim.append(len(trail))
            prop_head = len(trail)
            dec_lit = best_v if saved_phase.get(best_v, False) else -best_v
            assign(dec_lit, None)
