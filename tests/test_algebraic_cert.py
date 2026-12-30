"""Tests for Farkas / Chvatal-Gomory ILP, Buchberger Nullstellensatz, and exact LDL^T SOS."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import algebraic_cert
import poly

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


class OfflineAlgebraicCert(unittest.TestCase):
    def test_farkas_and_cg_and_bb_ilp(self):
        x, y, z = poly.var(0), poly.var(1), poly.var(2)
        # Pure LP infeasible: x + y >= 3, x <= 1, y <= 1.
        p_lp = algebraic_cert.prove_ilp(
            [0, 1], [],
            [poly.sub(poly.add(x, y), poly.const(3)),
             poly.sub(poly.const(1), x),
             poly.sub(poly.const(1), y)],
        )
        self.assertIsNotNone(p_lp)
        self.assertEqual(p_lp['tree']['kind'], 'farkas')

        # Pure integer infeasible (LP feasible at x = y = 1/2): 2*x + 2*y = 1.
        p_cg = algebraic_cert.prove_ilp([0, 1], [poly.sub(poly.scale(poly.add(x, y), 2), poly.const(1))], [])
        self.assertIsNotNone(p_cg)

        # Pure integer infeasible with inequalities only: 2*x + 2*y >= 1, 2*x + 2*y <= 1.
        p_ineq = algebraic_cert.prove_ilp(
            [0, 1], [],
            [poly.sub(poly.scale(poly.add(x, y), 2), poly.const(1)),
             poly.sub(poly.const(1), poly.scale(poly.add(x, y), 2))],
        )
        self.assertIsNotNone(p_ineq)

        # 3-variable LP/ILP solvable control: x + y + z = 3, x >= 1, y >= 1, z >= 1 -> (1, 1, 1).
        self.assertIsNone(algebraic_cert.prove_ilp(
            [0, 1, 2],
            [poly.sub(poly.add(poly.add(x, y), z), poly.const(3))],
            [poly.sub(x, poly.const(1)), poly.sub(y, poly.const(1)), poly.sub(z, poly.const(1))],
        ))

    def test_six_variable_nullstellensatz(self):
        vs = [poly.var(i) for i in range(6)]
        eqs = [
            poly.sub(poly.mul(vs[0], vs[1]), vs[2]),
            poly.sub(poly.mul(vs[2], vs[3]), vs[4]),
            poly.sub(poly.mul(vs[4], vs[5]), poly.const(1)),
            poly.mul(poly.mul(vs[0], vs[1]), poly.mul(vs[3], vs[5])),
        ]
        plan = algebraic_cert.prove_nullstellensatz(eqs)
        self.assertIsNotNone(plan)
        self.assertEqual(plan['kind'], 'nullstellensatz')
        # Verify exact polynomial cofactor identity.
        acc = {}
        for q, e in zip(plan['cofactors'], eqs):
            if q:
                acc = poly.add(acc, poly.mul(q, e))
        self.assertEqual(acc, poly.const(plan['const']))
        # Solvable control: drop the last zero constraint -> (1,1,1,1,1,1) solves it.
        self.assertIsNone(algebraic_cert.prove_nullstellensatz(eqs[:3]))

    def test_sos_and_bounding_boxes(self):
        x, y, z = poly.var(0), poly.var(1), poly.var(2)
        # x^2 - 2xy + 2y^2 - 2y + 2 = (x-y)^2 + (y-1)^2 + 1 = 0 -> SOS refutation.
        p = poly.add(
            poly.add(poly.mul(x, x), poly.scale(poly.mul(x, y), -2)),
            poly.add(poly.scale(poly.mul(y, y), 2), poly.add(poly.scale(y, -2), poly.const(2))),
        )
        plan = algebraic_cert.prove_sos([0, 1], [p], [])
        self.assertIsNotNone(plan)
        self.assertEqual(plan['kind'], 'sos_direct')

        # Solvable control: shift constant from +2 to +1 -> (1, 1) solves it.
        p_sol = poly.sub(p, poly.const(1))
        self.assertIsNone(algebraic_cert.prove_sos([0, 1], [p_sol], []))

        # SOS + ILP Positivstellensatz bridge: x^2 + y^2 - z = 0, z <= -1.
        p_bridge = algebraic_cert.prove_sos(
            [0, 1, 2],
            [poly.sub(poly.add(poly.mul(x, x), poly.mul(y, y)), z)],
            [poly.sub(poly.const(-1), z)],
        )
        self.assertIsNotNone(p_bridge)
        self.assertEqual(p_bridge['kind'], 'sos_ilp')

        # Exact SOS bounding box: x^2 + 2*y^2 = 7 => |x| <= 2, |y| <= 1.
        eq_box = poly.sub(poly.add(poly.mul(x, x), poly.scale(poly.mul(y, y), 2)), poly.const(7))
        bounds = algebraic_cert.sos_bounds([eq_box], [])
        self.assertEqual(bounds[0]['bound'], 2)
        self.assertEqual(bounds[1]['bound'], 1)


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class LiveAlgebraicCert(unittest.TestCase):
    def test_live_ilp_sos_nullstellensatz(self):
        cases = {
            # Multi-variable Farkas ILP.
            'ilp_farkas': '∀ x y z : ℤ, x + y + z ≥ 10 → x ≤ 3 → y ≤ 3 → z ≤ 3 → False',
            # Pure integer infeasibility (LP feasible at 1/2): Chvatal-Gomory cut.
            'ilp_cg': '∀ x y : ℤ, 2*x + 2*y ≥ 1 → 2*x + 2*y ≤ 1 → False',
            # Solvable ILP control: x = 4, y = 3, z = 3.
            'ilp_control': '∀ x y z : ℤ, x + y + z ≥ 10 → x ≤ 4 → y ≤ 3 → z ≤ 3 → False',
            # 6-variable Nullstellensatz (beyond the old 5-variable ceiling).
            'ns_six': '∀ a b c d e f : ℤ, a*b = c → c*d = e → e*f = 1 → a*b*d*f = 0 → False',
            'ns_six_control': '∀ a b c d e f : ℤ, a*b = c → c*d = e → e*f = 1 → a*b*d*f = 1 → False',
            # Quadratic SOS refutation (solvable mod every small prime, closed by LDL^T).
            'sos_quad': '∀ x y : ℤ, x^2 - 2*x*y + 2*y^2 - 2*y + 2 = 0 → False',
            'sos_quad_control': '∀ x y : ℤ, x^2 - 2*x*y + 2*y^2 - 2*y + 1 = 0 → False',
            # Quartic SOS refutation.
            'sos_quartic': '∀ x y : ℤ, x^4 + y^4 - 2*x^2*y^2 + x^2 + 1 = 0 → False',
            # Positivstellensatz SOS + Farkas bridge.
            'sos_bridge': '∀ x y z : ℤ, x^2 + y^2 = z → z ≤ -1 → False',
            'sos_bridge_control': '∀ x y z : ℤ, x^2 + y^2 = z → z ≤ 0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual(
            {k: r['status'] for k, r in rows.items()},
            {
                'ilp_farkas': 'PROVED',
                'ilp_cg': 'PROVED',
                'ilp_control': 'UNKNOWN',
                'ns_six': 'PROVED',
                'ns_six_control': 'UNKNOWN',
                'sos_quad': 'PROVED',
                'sos_quad_control': 'UNKNOWN',
                'sos_quartic': 'PROVED',
                'sos_bridge': 'PROVED',
                'sos_bridge_control': 'UNKNOWN',
            },
        )
        for k in ('ns_six', 'sos_quad', 'sos_quartic'):
            self.assertEqual(rows[k]['seed']['method'], 'algebraic_cert')


if __name__ == '__main__':
    unittest.main()
