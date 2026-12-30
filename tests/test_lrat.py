"""Tests for kernel-checked SAT/LRAT refutation and finite-domain/CSP/bounded-int encoders."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from theorems import ROOT, search, tool_env
import lrat
import poly

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


class OfflineLrat(unittest.TestCase):
    def test_graph_coloring_and_pigeonhole(self):
        # K4 is not 3-colorable (UNSAT); K3 is 3-colorable (SAT).
        n4, c4 = lrat.encode_graph_coloring(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)
        st4, steps4 = lrat.solve_cnf_lrat(n4, c4, use_cadical=False)
        self.assertEqual(st4, 'UNSAT')
        self.assertTrue(lrat.verify_lrat(c4, steps4))

        n3, c3 = lrat.encode_graph_coloring(3, [(0, 1), (0, 2), (1, 2)], 3)
        st3, model3 = lrat.solve_cnf_lrat(n3, c3, use_cadical=False)
        self.assertEqual(st3, 'SAT')
        self.assertTrue(all(any((model3[abs(l)] if l > 0 else not model3[abs(l)]) for l in cl) for cl in c3))

        # PHP(4, 3) is UNSAT; PHP(3, 3) is SAT.
        np4, cp4 = lrat.encode_pigeonhole(4, 3)
        stp4, stepsp4 = lrat.solve_cnf_lrat(np4, cp4, use_cadical=False)
        self.assertEqual(stp4, 'UNSAT')
        self.assertTrue(lrat.verify_lrat(cp4, stepsp4))

        np3, cp3 = lrat.encode_pigeonhole(3, 3)
        stp3, _ = lrat.solve_cnf_lrat(np3, cp3, use_cadical=False)
        self.assertEqual(stp3, 'SAT')

    def test_tampered_lrat_rejected_in_python(self):
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        st, steps = lrat.solve_cnf_lrat(2, clauses, use_cadical=False)
        self.assertEqual(st, 'UNSAT')
        self.assertTrue(lrat.verify_lrat(clauses, steps))
        # Bogus proof claiming empty clause directly from clause 1 must fail.
        self.assertFalse(lrat.verify_lrat(clauses, [('add', 5, [], [1])]))
        # Dropping a clause makes the proof invalid.
        self.assertFalse(lrat.verify_lrat(clauses[:-1], steps))

    def test_bounded_int_with_sos_box(self):
        x, y = poly.var(0), poly.var(1)
        # x^2 + y^2 = 3 has no integer solutions (SOS bounds |x|,|y| <= 1, LRAT refutes).
        eq_unsat = poly.sub(poly.add(poly.mul(x, x), poly.mul(y, y)), poly.const(3))
        plan = lrat.discover_bounded([0, 1], [eq_unsat], [])
        self.assertIsNotNone(plan)
        self.assertTrue(lrat.verify_lrat(plan['clauses'], plan['steps']))
        # Solvable control: x^2 + y^2 = 5 -> (1, 2).
        eq_sat = poly.sub(poly.add(poly.mul(x, x), poly.mul(y, y)), poly.const(5))
        self.assertIsNone(lrat.discover_bounded([0, 1], [eq_sat], []))


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class LiveLrat(unittest.TestCase):
    def test_live_cli_csp_and_graph_coloring(self):
        cases = {
            'k4_3color': {
                'kind': 'graph_coloring',
                'vertices': 4,
                'edges': [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
                'colors': 3,
            },
            'k3_3color_sat': {
                'kind': 'graph_coloring',
                'vertices': 3,
                'edges': [[0, 1], [0, 2], [1, 2]],
                'colors': 3,
            },
            'php_4_3': {'kind': 'pigeonhole', 'pigeons': 4, 'holes': 3},
            'php_3_3_sat': {'kind': 'pigeonhole', 'pigeons': 3, 'holes': 3},
        }
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'lrat_proofs'
            report = lrat.certify_cases(cases, out, check_lean=True)
            self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
            self.assertEqual(report['proved'], 2)
            self.assertEqual(report['results']['k4_3color']['status'], 'PROVED')
            self.assertEqual(report['results']['php_4_3']['status'], 'PROVED')
            self.assertEqual(report['results']['k3_3color_sat']['status'], 'SAT')
            self.assertEqual(report['results']['php_3_3_sat']['status'], 'SAT')

    def test_live_bounded_integer_and_sos_box_in_theorems(self):
        cases = {
            # Finite-domain graph-like integer coloring directly in Lean!
            'int_k4': (
                '∀ a b c d : ℤ, '
                '(a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → '
                '(c = 0 ∨ c = 1 ∨ c = 2) → (d = 0 ∨ d = 1 ∨ d = 2) → '
                'a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False'
            ),
            # Solvable control: drop edge c ≠ d -> (0, 1, 2, 2).
            'int_k4_control': (
                '∀ a b c d : ℤ, '
                '(a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → '
                '(c = 0 ∨ c = 1 ∨ c = 2) → (d = 0 ∨ d = 1 ∨ d = 2) → '
                'a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → False'
            ),
            # SOS bounding box + LRAT on a polynomial with no small-modulus obstruction at mod 2..4?
            # 2*x^2 + 3*y^2 = 7 has no integer solution (|x| <= 1, |y| <= 1).
            'sos_box_lrat': '∀ x y : ℤ, 2*x^2 + 3*y^2 = 7 → False',
            'sos_box_control': '∀ x y : ℤ, 2*x^2 + 3*y^2 = 5 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual(
            {k: r['status'] for k, r in rows.items()},
            {
                'int_k4': 'PROVED',
                'int_k4_control': 'UNKNOWN',
                'sos_box_lrat': 'PROVED',
                'sos_box_control': 'UNKNOWN',
            },
        )
        self.assertEqual(rows['int_k4']['seed']['method'], 'lrat')

    def test_tampered_lrat_rejected_by_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            shutil.copyfile(ROOT / 'lean' / 'Lrat.lean', src / 'Lrat.lean')
            subprocess.run(['lean', '-o', 'Lrat.olean', 'Lrat.lean'], cwd=src, env=ENV, check=True)
            bad = (
                'import Lrat\n'
                'theorem bad : ∀ α : Nat → Bool, ¬ Adynatos.Lrat.evalFormula α [[1, 2], [-1, 2]] :=\n'
                '  Adynatos.Lrat.lrat_unsat [[1, 2], [-1, 2]] [.add 3 [] [1]] (by decide +kernel)\n'
            )
            env = dict(ENV)
            env['LEAN_PATH'] = f'.:{env.get("LEAN_PATH", "")}'
            proc = subprocess.run(['lean', '--stdin'], input=bad, cwd=src, env=env,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(proc.returncode, 0)


if __name__ == '__main__':
    unittest.main()
