"""Automated enforcement of the Adynatos Performance Doctrine (docs/performance-doctrine.md).

Checks Law 0 + all eight doctrine principles across both original and new engines,
and verifies the doctrine document and root AGENTS.md mandate remain intact:
  P1. Full decomposition & factorization (Tarjan components, block SOS)
  P2. Canonical quotienting & symmetry collapse
  P3. Cheap-before-expensive witness screening (< 100 ms on solvable controls)
  P4. Reflected parameterized checkers & proof-size budgets
  P5. Minimal core extraction & dead-step/dead-cut pruning
  P6. Swell-controlled exact arithmetic & CDCL/LRAT speed
  P7. Explicit-context, zero-search tactic hygiene (0 `simp_all`, 0 bare `linarith`, 0 `interval_cases`)
  P8. Minimal dependency closure & zero untrusted tokens across all `lean/*.lean`
"""
from pathlib import Path
import re
import time
import unittest

import theorems
import algebraic_cert
import compose
import descent2
import leanpipe
import linked_identity
import lrat
import poly
import quadratic_identity as qi
import reciprocity
import registry

ROOT = Path(__file__).resolve().parent.parent


def _has_bare_linarith(proof_src):
    for line in proof_src.splitlines():
        s = line.strip()
        if re.search(r'\b(n?linarith)\b(?!\s+only\b)', s):
            return True
    return False


class PerformanceRubricTests(unittest.TestCase):
    def test_soundness_and_minimal_import_closure(self):
        # Verify the Performance Doctrine doc and root AGENTS.md mandate exist and link cleanly.
        doctrine = ROOT / 'docs' / 'performance-doctrine.md'
        agents_md = ROOT / 'AGENTS.md'
        self.assertTrue(doctrine.is_file(), 'missing docs/performance-doctrine.md')
        self.assertTrue(agents_md.is_file(), 'missing AGENTS.md')
        self.assertIn('docs/performance-doctrine.md', agents_md.read_text())

        # P8 + Hard Soundness: zero untrusted tokens in every Lean file.
        lean_files = sorted((ROOT / 'lean').glob('*.lean'))
        self.assertTrue(lean_files)
        for path in lean_files:
            bad = leanpipe.untrusted(path.read_text(), '')
            self.assertIsNone(bad, f'untrusted tokens in {path.name}: {bad}')

        # Verify stripped unnecessary imports (check `import` lines, not docstrings).
        def imports_of(name):
            src = (ROOT / 'lean' / name).read_text()
            return '\n'.join(re.findall(r'^\s*import\s+.*$', src, re.M))

        alg_imp = imports_of('AlgebraicCert.lean')
        self.assertNotIn('ZMod', alg_imp)
        self.assertNotIn('IntervalCases', alg_imp)

        d2_imp = imports_of('Descent2.lean')
        self.assertNotIn('FLT.Four', d2_imp)

        qr_imp = imports_of('QuarticReciprocity.lean')
        for mod in ('CubeSymbol', 'SplitNorm', 'QuadraticIdentity'):
            self.assertNotIn(mod, qr_imp)

        cr_imp = imports_of('Reciprocity.lean')
        for mod in ('QuadraticIdentity', 'SumTwoSquares', 'QuadraticReciprocity'):
            self.assertNotIn(mod, cr_imp)

        # The Hilbert symbol and its edge are stated for integers alone, so that module
        # imports nothing of the engine. The linked step adds the identity module it reads
        # the residues with.
        hs_imp = imports_of('HilbertSymbol.lean')
        self.assertEqual(re.findall(r'import\s+(?!Mathlib\.)\S+', hs_imp), [])
        li_imp = imports_of('LinkedIdentity.lean')
        self.assertEqual(re.findall(r'import\s+(\S+)', li_imp), ['HilbertSymbol', 'QuadraticIdentity'])

    def test_minimal_steps_modules_routing(self):
        # Pure quartic reciprocity must not pull in CubeSymbol/SplitNorm/QuadraticIdentity.
        q_seed = dict(method='reciprocity', plan=dict(kind='quartic'))
        q_mods, _, _ = theorems._steps_modules([q_seed])
        self.assertIn('QuarticReciprocity', q_mods)
        for heavy in ('CubeSymbol', 'SplitNorm', 'QuadraticIdentity', 'Reciprocity'):
            self.assertNotIn(heavy, q_mods)

        # Pure cubic reciprocity must not pull in QuadraticIdentity or QuarticReciprocity.
        c_seed = dict(method='reciprocity', plan=dict(kind='cubic'))
        c_mods, _, _ = theorems._steps_modules([c_seed])
        self.assertIn('Reciprocity', c_mods)
        for extra in ('QuadraticIdentity', 'QuarticReciprocity'):
            self.assertNotIn(extra, c_mods)

        # A linked pair routes the identity module and its own two, and no other library.
        l_seed = dict(method='linked_identity', plan={})
        l_mods, _, _ = theorems._steps_modules([l_seed])
        self.assertEqual(l_mods, ['Jump', 'QuadraticIdentity', 'HilbertSymbol', 'LinkedIdentity'])

    def test_descent2_proof_size_and_hygiene(self):
        targets = [(7, 3), (1, 21), (7, 12), (13, 1), (3, 31)]
        tot_lines = 0
        tot_nn = 0
        for A, B in targets:
            eq = {((0, 4),): A, ((1, 4),): -A, ((2, 4),): -B}
            diseq = {((0, 1), (1, 1), (2, 1)): 1}
            rec = dict(polynomials=[poly.to_tree(eq)], disequalities=[dict(poly=poly.to_tree(diseq))],
                       inequalities=[], disjunctions=[])
            seed = descent2.discover(rec)
            self.assertIsNotNone(seed)
            _, proof = descent2.emit(None, seed['variables'], seed['plan'])
            self.assertNotIn('simp_all', proof)
            self.assertNotIn('interval_cases', proof)
            self.assertFalse(_has_bare_linarith(proof))
            tot_lines += proof.count('\n') + 1
            tot_nn += proof.count('norm_num')
        # Down from 3,745 lines and 1,974 `norm_num` before the rubric!
        self.assertLess(tot_lines, 650)
        self.assertLess(tot_nn, 300)

    def test_lrat_core_pruning_hygiene_and_speed(self):
        # 1. Bounded-int UNSAT-core pruning + zero `simp_all` / `by_cases`.
        p_k4 = lrat.discover_bounded(
            [0, 1, 2, 3], [], [],
            [{((i, 1),): 1, ((j, 1),): -1} for i in range(4) for j in range(i + 1, 4)],
            [dict(var=i, values=[0, 1, 2]) for i in range(4)],
        )
        self.assertIsNotNone(p_k4)
        self.assertLess(len(p_k4['clauses']), 34)  # core pruning dropped dead clauses
        _, proof_k4 = lrat.emit(None, None, p_k4)
        self.assertNotIn('simp_all', proof_k4)
        self.assertNotIn('by_cases', proof_k4)
        self.assertLess(proof_k4.count('\n') + 1, 90)  # down from 164 lines

        p_sq = lrat.discover_bounded([0, 1], [{((0, 2),): 1, ((1, 2),): 1, (): -15}], [])
        self.assertIsNotNone(p_sq)
        self.assertLess(len(p_sq['clauses']), 93)
        _, proof_sq = lrat.emit(None, None, p_sq)
        self.assertNotIn('simp_all', proof_sq)
        self.assertNotIn('by_cases', proof_sq)
        self.assertLess(proof_sq.count('\n') + 1, 180)  # down from 415 lines

        # 2. Pure-Python CDCL with direct 1-UIP RUP hints + step trimming.
        for name, (nv, cl) in [
            ('k5_4col', lrat.encode_graph_coloring(5, [(i, j) for i in range(5) for j in range(i + 1, 5)], 4)),
            ('php_5_4', lrat.encode_pigeonhole(5, 4)),
        ]:
            t0 = time.perf_counter()
            st, steps = lrat.solve_cnf_lrat(nv, cl, use_cadical=False)
            dt = time.perf_counter() - t0
            self.assertEqual(st, 'UNSAT', name)
            self.assertTrue(lrat.verify_lrat(cl, steps), name)
            self.assertTrue(all(s[0] == 'add' for s in steps), name)  # dead `del` stripped
            self.assertLess(dt, 0.25, f'{name} took {dt:.3f}s')

    def test_reciprocity_proof_size_and_hygiene(self):
        cases = [
            ({'aab': 1, 'aa': 5, 'bbb': 1, 'bb': 5, 'bbbb': 2, '': -1}, reciprocity.search_quartic),
            ({'aab': 1, 'aa': 5, 'bbb': 1, 'bb': 5, 'bbbb': 8, '': -1}, reciprocity.search_quartic),
            ({'aab': 1, 'aa': 2, 'abb': -1, 'ab': -2, 'bbb': -3, 'bb': 2, '': -1}, reciprocity.search_cubic),
        ]
        for p, fn in cases:
            pl = fn(p, 'ab')
            self.assertIsNotNone(pl)
            _, proof = reciprocity.emit(p, 'ab', pl)
            self.assertNotIn('simp_all', proof)
            self.assertLessEqual(proof.count('\n') + 1, 22)

    def test_linked_identity_proof_size_hygiene_and_control(self):
        # x^4 + xy + y^3 + y^2 - 3 = 0 with its pair 2x - y + 1 and -5x - 2y + 8 given, so
        # that nothing is searched here.
        p = {'aaaa': 1, 'ab': 1, 'bbb': 1, 'bb': 1, '': -3}
        xv, yv, sigma, F = linked_identity.curve(p)
        plan = linked_identity.certificate(F, linked_identity.parts(F), (-1, [1, 2]), (-2, [8, -5]))
        self.assertIsNotNone(plan)
        _, proof = linked_identity.emit(p, 'ab', linked_identity.export(xv, yv, sigma, plan))
        for token in ('simp_all', 'interval_cases', 'by_cases', 'native_decide'):
            self.assertNotIn(token, proof)
        self.assertFalse(_has_bare_linarith(proof))
        self.assertNotRegex(proof, r'\bsimp\b(?!\s+only\b)')
        # P4: one reflected scan for each of the places 2, 3, 7 and 37, read by the kernel.
        self.assertEqual(len(plan['local']), 4)
        self.assertEqual(proof.count('List.length_nil]; decide +kernel) eq'), 4)
        self.assertLess(proof.count('\n') + 1, 80)
        self.assertLess(proof.count('norm_num'), 30)

        # P3: the control with the point (0, 0) is rejected before any search.
        control = {term: c for term, c in p.items() if term}
        tree = compose.tree(control, {'a': 0, 'b': 1})
        t0 = time.perf_counter()
        self.assertIsNone(linked_identity.discover([tree]))
        self.assertLess(time.perf_counter() - t0, 0.1)

    def test_algebraic_cert_pruning_hygiene_and_block_sos(self):
        # Diamond ILP + 2 decoy GCD inequalities must drop both decoys and emit 0 bare `linarith`.
        ineqs = [
            {((0, 1),): 2, ((1, 1),): 2, (): -1},
            {((0, 1),): -2, ((1, 1),): -2, (): 3},
            {((0, 1),): 2, ((1, 1),): -2, (): 1},
            {((0, 1),): -2, ((1, 1),): 2, (): 1},
            {((0, 1),): 4, ((1, 1),): 4, (): 1},
            {((0, 1),): 6, ((1, 1),): -6, (): 5},
        ]
        plan = algebraic_cert.prove_ilp([0, 1], [], ineqs)
        self.assertIsNotNone(plan)
        self.assertEqual(plan['ineq_indices'], [0, 1, 2, 3])
        _, proof = algebraic_cert.emit(None, None, dict(plan, vars_list=[0, 1], eqs=[], ineqs=ineqs))
        self.assertFalse(_has_bare_linarith(proof))
        self.assertNotIn('simp_all', proof)

        # P1 Tarjan variable-block decomposition handles 8-var quartic SOS cleanly.
        p8 = {
            ((0, 4),): 1, ((0, 2), (1, 2)): -2, ((1, 4),): 1,
            ((2, 4),): 1, ((2, 2), (3, 2)): -2, ((3, 4),): 1,
            ((4, 4),): 1, ((4, 2), (5, 2)): -2, ((5, 4),): 1,
            ((6, 4),): 1, ((6, 2), (7, 2)): -2, ((7, 4),): 1,
            (): 1,
        }
        dec = algebraic_cert.sos_decompose_poly(p8)
        self.assertIsNotNone(dec)
        self.assertEqual(len(dec[1]), 4)

    def test_compose_tarjan_components_and_hygiene(self):
        # Decoupled 6-var system: solvable 4-var block + impossible 2-var divisor-split block.
        rec = dict(
            id='decoupled',
            polynomials=[
                poly.to_tree({((0, 4),): 1, ((1, 4),): 1, ((2, 4),): 1, ((3, 4),): -1}),
                poly.to_tree({((4, 1), (5, 1)): 1, (): -6}),
                poly.to_tree({((4, 2),): 1, ((5, 2),): 1, (): -15}),
            ],
            inequalities=[], disequalities=[], disjunctions=[],
        )
        plan = compose.solve_context(rec, registry.METHODS)
        self.assertIsNotNone(plan)
        self.assertEqual(plan['root_ctx']['vars'], [4, 5])
        _, proof = compose.emit_context(plan)
        self.assertNotIn('interval_cases', proof)
        self.assertNotIn('ZMod', proof)
        self.assertNotIn('simp_all', proof)

    def test_fast_solvable_control_rejection(self):
        # P3 Cheap-before-expensive: controls that previously took 5.9s - 434s must reject in < 100 ms.
        # 1. control_zero: y^3 = x^6 + 2x + 27 (root (0, 3))
        t0 = time.perf_counter()
        F_cz = qi.curve({'bbb': 1, 'aaaaaa': -1, 'a': -2, '': -27})[3]
        self.assertIsNone(qi.search(F_cz))
        self.assertLess(time.perf_counter() - t0, 0.1)

        # 2. t75_r4c1_ctrl: y^2 + (x+1)y - x^3 - 2 = 0 (solvable at x=0, y=1)
        t0 = time.perf_counter()
        p_qctrl = {'bb': 1, 'ab': 1, 'b': 1, 'aaa': -1, '': -2}
        self.assertIsNotNone(qi.quad_curve(p_qctrl))
        self.assertIsNone(qi.search_quad(p_qctrl))
        self.assertLess(time.perf_counter() - t0, 0.1)

        # 3. quartic_ctrl_15 across descent2, algebraic_cert, and compose_andor
        eq = {((0, 4),): 1, ((1, 4),): -1, ((2, 4),): -15}
        diseq = {((0, 1), (1, 1), (2, 1)): 1}
        rec = dict(id='ctrl15', polynomials=[poly.to_tree(eq)], divides=[],
                   inequalities=[], disequalities=[dict(poly=poly.to_tree(diseq))], disjunctions=[])
        t0 = time.perf_counter()
        self.assertIsNone(descent2.discover(rec))
        self.assertIsNone(algebraic_cert.discover(rec))
        self.assertIsNone(compose.discover_context(rec, registry.METHODS))
        self.assertLess(time.perf_counter() - t0, 0.1)


if __name__ == '__main__':
    unittest.main()
