"""Tests for certified 2-descent (`engine/descent2.py` + `lean/Descent2.lean`)."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import descent2

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


class OfflineDescent2(unittest.TestCase):
    def test_transfer100_quartics_and_controls(self):
        # 8 of 10 quartics in benchmarks/transfer100.json are solved by certified 2-descent.
        targets = {
            'quartic_1': (7, 3),
            'quartic_2': (3, 13),
            'quartic_4': (1, 21),
            'quartic_5': (7, 12),
            'quartic_6': (13, 1),
            'quartic_7': (3, 23),
            'quartic_9': (3, 29),
            'quartic_10': (3, 31),
        }
        for name, (A, B) in targets.items():
            with self.subTest(name):
                self.assertIsNotNone(descent2.solve_quartic(A, B))

        # Solvable false controls: (2,1,1) -> 15; (3,1,2) -> 5; (3,2,1) -> 65; (2,1,1) -> 7*(15)=105.
        for A, B in ((1, 15), (1, 5), (1, 65), (7, 105), (3, 45)):
            from math import gcd
            g = gcd(A, B)
            with self.subTest((A, B)):
                self.assertIsNone(descent2.solve_quartic(A // g, B // g))


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class LiveDescent2(unittest.TestCase):
    def test_live_all_closer_families_and_controls(self):
        # Covers every 2-descent leaf closer in Lean + Nanoda:
        #   - quartic_1: FLT4 + local_mod
        #   - quartic_4: Pythagorean 2-descent + mod-16 obstruction
        #   - quartic_5: forced-even peeling + FLT4
        #   - quartic_6: Sophie Germain factorization + FLT4
        #   - quartic_10: Pythagorean 2-descent + local mod 3 / mod 16
        cases = {
            'quartic_1': '∀ x y z : ℤ, 7*(x^4 - y^4) = 3*z^4 → x*y*z ≠ 0 → False',
            'quartic_4': '∀ x y z : ℤ, x^4 - y^4 = 21*z^4 → x*y*z ≠ 0 → False',
            'quartic_5': '∀ x y z : ℤ, 7*(x^4 - y^4) = 12*z^4 → x*y*z ≠ 0 → False',
            'quartic_6': '∀ x y z : ℤ, 13*(x^4 - y^4) = z^4 → x*y*z ≠ 0 → False',
            'quartic_10': '∀ x y z : ℤ, 3*(x^4 - y^4) = 31*z^4 → x*y*z ≠ 0 → False',
            # Solvable controls: (x, y, z) = (2, 1, 1) solves x^4 - y^4 = 15*z^4;
            # (3, 1, 2) solves x^4 - y^4 = 5*z^4.
            'quartic_ctrl_15': '∀ x y z : ℤ, x^4 - y^4 = 15*z^4 → x*y*z ≠ 0 → False',
            'quartic_ctrl_5': '∀ x y z : ℤ, x^4 - y^4 = 5*z^4 → x*y*z ≠ 0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual(
            {k: r['status'] for k, r in rows.items()},
            {
                'quartic_1': 'PROVED',
                'quartic_4': 'PROVED',
                'quartic_5': 'PROVED',
                'quartic_6': 'PROVED',
                'quartic_10': 'PROVED',
                'quartic_ctrl_15': 'UNKNOWN',
                'quartic_ctrl_5': 'UNKNOWN',
            },
        )
        for k in ('quartic_1', 'quartic_4', 'quartic_5', 'quartic_6', 'quartic_10'):
            self.assertEqual(rows[k]['seed']['method'], 'descent2')


if __name__ == '__main__':
    unittest.main()
