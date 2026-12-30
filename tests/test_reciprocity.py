"""Tests for generalized cubic and Gauss quartic reciprocity obstructions."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import reciprocity

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


class OfflineReciprocity(unittest.TestCase):
    def test_cubic_and_quartic_discovery(self):
        # Quartic d = 2: (x^2 + y^2)*(y + 5) = 1 - 2*y^4
        p_q2 = {'aab': 1, 'aa': 5, 'bbb': 1, 'bb': 5, 'bbbb': 2, '': -1}
        pl_q2 = reciprocity.search_quartic(p_q2, 'ab')
        self.assertIsNotNone(pl_q2)
        self.assertEqual((pl_q2['kind'], pl_q2['d']), ('quartic', 2))

        # Quartic d = 8: (x^2 + y^2)*(y + 5) = 1 - 8*y^4
        p_q8 = {'aab': 1, 'aa': 5, 'bbb': 1, 'bb': 5, 'bbbb': 8, '': -1}
        pl_q8 = reciprocity.search_quartic(p_q8, 'ab')
        self.assertIsNotNone(pl_q8)
        self.assertEqual((pl_q8['kind'], pl_q8['d']), ('quartic', 8))

        # Cubic d = ±4: (x^2 - x*y + y^2)*(y + 2) = 1 + 4*y^3
        p_c4 = {'aab': 1, 'aa': 2, 'abb': -1, 'ab': -2, 'bbb': -3, 'bb': 2, '': -1}
        pl_c4 = reciprocity.search_cubic(p_c4, 'ab')
        self.assertIsNotNone(pl_c4)
        self.assertEqual(pl_c4['kind'], 'cubic')
        self.assertIn(pl_c4['d'], (4, -4))

        # Solvable control: (x, y) = (1, 0) solves (x^2 + y^2)*(y + 1) = 1 - 2*y^4.
        p_ctrl = {'aab': 1, 'aa': 1, 'bbb': 1, 'bb': 1, 'bbbb': 2, '': -1}
        self.assertIsNone(reciprocity.search(p_ctrl, 'ab'))


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class LiveReciprocity(unittest.TestCase):
    def test_live_cubic_and_quartic_reciprocity(self):
        cases = {
            'quartic_d2': '∀ x y : ℤ, (x^2 + y^2)*(y + 5) = 1 - 2*y^4 → False',
            'quartic_d8': '∀ x y : ℤ, (x^2 + y^2)*(y + 5) = 1 - 8*y^4 → False',
            'cubic_d4_a': '∀ x y : ℤ, (x^2 - x*y + y^2)*(y + 2) = 1 + 4*y^3 → False',
            'cubic_d4_b': '∀ x y : ℤ, (x^2 - x*y + y^2)*(y + 5) = 1 + 4*y^3 → False',
            # Solvable controls: (x, y) = (1, 0) solves both!
            'quartic_ctrl': '∀ x y : ℤ, (x^2 + y^2)*(y + 1) = 1 - 2*y^4 → False',
            'cubic_ctrl': '∀ x y : ℤ, (x^2 - x*y + y^2)*(y + 1) = 1 + 4*y^3 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual(
            {k: r['status'] for k, r in rows.items()},
            {
                'quartic_d2': 'PROVED',
                'quartic_d8': 'PROVED',
                'cubic_d4_a': 'PROVED',
                'cubic_d4_b': 'PROVED',
                'quartic_ctrl': 'UNKNOWN',
                'cubic_ctrl': 'UNKNOWN',
            },
        )
        for k in ('quartic_d2', 'quartic_d8', 'cubic_d4_a', 'cubic_d4_b'):
            self.assertEqual(rows[k]['seed']['method'], 'reciprocity')


if __name__ == '__main__':
    unittest.main()
