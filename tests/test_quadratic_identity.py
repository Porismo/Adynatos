"""Quadratic identities H*T = U^2 + d*V^2 on cubic curves in y, found from the equation alone."""
from itertools import islice
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import quadratic_identity as identity

# y^3 - y = x^4 + 2x - 2 (Grechuk and Go, Proposition 6), with y = a and x = b.
PROP6 = {'aaa': 1, 'a': -1, 'bbbb': -1, 'b': -2, '': 2}
# y^3 + y = x^4 + x + 4 (Proposition 7).
PROP7 = {'aaa': 1, 'a': 1, 'bbbb': -1, 'b': -1, '': -4}
# y^3 + y^2 - y = x^4 + x + 2 and y^3 + xy = x^4 + x + 4 (Table 1).
R7C3 = {'aaa': 1, 'aa': 1, 'a': -1, 'bbbb': -1, 'b': -1, '': -2}
R2C3 = {'aaa': 1, 'ab': 1, 'bbbb': -1, 'b': -1, '': -4}
# y^3 + y^2 + xy - 3 = x^5, y^3 + 2xy + y + 2x + 1 = x^6 and x^8 + y^3 - y^2 + 4 = 0: no curves
# of the paper.
QUINTIC = {'aaa': 1, 'aa': 1, 'ab': 1, 'bbbbb': -1, '': -3}
SEXTIC = {'aaa': 1, 'ab': 2, 'a': 1, 'bbbbbb': -1, 'b': 2, '': 1}
OCTIC = {'aaa': 1, 'aa': -1, 'bbbbbbbb': 1, '': 4}
# y^3 - y^2 - 2xy - 6y = x^4 - 2x - 2: for H = y - 1, three x between the cuts need a prime.
EXCLUDED = {'aaa': 1, 'aa': -1, 'ab': -2, 'a': -6, 'bbbb': -1, 'b': 2, '': 2}
# x^4 + x + y^3 + 2y^2 + 2 = 0 with x = a and y = b: E34653732_1 of Grechuk and Go, in the batch
# of the second held-out test that was run first. H = 3y^2 + 4y + x^2 - x + 7 with d = 3 is its
# 70,138th candidate.
SWEPT = {'aaaa': 1, 'a': 1, 'bbb': 1, 'bb': 2, '': 2}
SWEPT_H = (3, [4], [7, -1, 1])


def curve(poly):
    return identity.curve(poly)[3]


def at(p, x, y=0):
    if isinstance(p, list):
        return sum(c * x ** i for i, c in enumerate(p))
    return sum(c * x ** i * y ** j for (i, j), c in p.items())


class Certificates(unittest.TestCase):
    def test_shape(self):
        x, y, sigma, F = identity.curve({k: -c for k, c in PROP6.items()})
        self.assertEqual((x, y, sigma), ('b', 'a', -1))
        self.assertEqual(F, curve(PROP6))
        # A Mordell curve has no quartic, and two cubes leave no variable of degree 4.
        self.assertIsNone(identity.curve({'aaa': 1, 'bb': -1, '': -17}))
        self.assertIsNone(identity.curve({'aaa': 1, 'bbb': 1, '': -5}))
        # c may have any degree from four up, and no other term a higher degree in x.
        self.assertEqual(identity.curve(QUINTIC)[:3], ('b', 'a', 1))
        self.assertEqual(identity.curve(SEXTIC)[:3], ('b', 'a', 1))
        self.assertEqual(identity.curve(OCTIC)[:3], ('b', 'a', 1))
        self.assertIsNone(identity.curve({**PROP6, 'abbbbb': 1}))

    def test_paper_numbers(self):
        # The Bezout constants and the swept primes the paper reports for its own H.
        F = curve(PROP6)
        plan = identity.certificate(F, identity.parts(F), (1, [-2, -2], [3, 0, 4]), [1])
        self.assertEqual((plan['d'], plan['kappa'], plan['N'], plan['bad']), (1, 1, 1216, [19]))
        self.assertEqual((plan['U'], plan['V']), ([0, 12, -2, 8, 1], [-4, 0, 2, 2]))
        F = curve(PROP7)
        plan = identity.certificate(F, identity.parts(F), (1, [1], [5, 4, 2]), [3])
        self.assertEqual((plan['d'], plan['kappa'], plan['N'], plan['bad']), (3, 4, 1190, [5, 17]))

    def test_swept_primes(self):
        # The Bezout constant is 2^6 * 3^3 * 5 * 17 * 4391. The symbol of -3 is -1 at 5, 17 and
        # 4391, and a sweep modulo each finds no common zero.
        F = curve(SWEPT)
        plan = identity.certificate(F, identity.parts(F), SWEPT_H, [3])
        self.assertEqual((plan['kappa'], plan['N'], plan['bad']), (12, 644950080, [5, 17, 4391]))
        # x^4 + x + y^3 + 2y^2 = 0 has the point (0, 0), and the same H no longer closes.
        soluble = curve({t: c for t, c in SWEPT.items() if t})
        self.assertIsNone(identity.certificate(soluble, identity.parts(soluble), SWEPT_H, identity.table().ds))
        # A prime above the limit is not swept, so the identity is left.
        self.addCleanup(setattr, identity, 'LIMIT_P', identity.LIMIT_P)
        identity.LIMIT_P = 4390
        self.assertIsNone(identity.certificate(F, identity.parts(F), SWEPT_H, [3]))

    def test_found_from_the_equation(self):
        # The search reaches H = y + x^2 + 4 before the paper's H. Completing the square in T
        # leaves G(x) = 3x^4 + 24x^2 + 44, nonnegative but of degree four.
        F = curve(PROP6)
        plan = identity.search(F, budget=400)
        self.assertEqual(plan['H'], {(0, 1): 1, (2, 0): 1, (0, 0): 4})
        self.assertEqual((plan['d'], plan['tried'], plan['sign']['G']), (1, 359, [44, 0, 24, 0, 3]))

    def test_sign_through_the_curve(self):
        # H = 2y + x + 2 with d = 7 needs H > 0. Completing the square in T leaves
        # G(x) = 12x^2 + 32x - 64, negative for -4 < x < 4/3, and no integer point lies over
        # the five integers between.
        F = curve(R7C3)
        abc = identity.parts(F)
        self.assertIsNone(identity.linear_sign(abc, (2, [2, 1]), 32))
        sign = identity.curve_sign(F, abc, (2, [2, 1]), 32)
        self.assertEqual((sign['G'], sign['left'], sign['right']), ([-64, 32, 12], -4, 2))
        self.assertEqual((sign['below'], sign['above']), ([0, 64, 12], [48, 80, 12]))
        self.assertEqual([x for x, _ in sign['fibres']], [-3, -2, -1, 0, 1])
        plan = identity.search(F, budget=200)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 2, (1, 0): 1, (0, 0): 2}, 7, 195))
        # y^3 + y^2 - y = x^4 + x + 1 has the point (0, 1), so its fibre over 0 is not empty.
        self.assertIsNone(identity.empty_fibre(curve({**R7C3, '': -1}), 0))

    def test_sign_through_the_discriminant(self):
        # For H = y - 1, completing the square in T leaves G(x) = 4x + 3, negative at every x < 0,
        # so no cut works. On the curve F_y^2 * W = -D + K * F, and -D > 0 at every integer.
        F = curve(R2C3)
        abc = identity.parts(F)
        self.assertIsNone(identity.linear_sign(abc, (1, [-1]), 1))
        self.assertIsNone(identity.curve_sign(F, abc, (1, [-1]), 1))
        sign = identity.disc_sign(F, abc, (1, [-1]), 1)
        self.assertEqual((sign['G'], sign['left'], sign['right'], sign['cases']), ([3, 4], -1, 0, []))
        self.assertEqual(sign['above'], [432, 216, 27, 4, 216, 54, 0, 0, 27])
        for x, y in ((0, 0), (2, -3), (-5, 7), (11, 4)):
            self.assertEqual(at(sign['Fy'], x, y) ** 2 * at(sign['W'], x, y),
                             at(sign['D'], x) + at(sign['K'], x, y) * at(F, x, y))

    def test_excluded_x(self):
        # At x = -1, 0 and 1 both G and -D are negative, and no y solves the equation modulo
        # 2, 5 and 2.
        F = curve(EXCLUDED)
        plan = identity.search(F, budget=100)
        sign = plan['sign']
        self.assertEqual((plan['H'], plan['d'], plan['tried'], sign['kind']), ({(0, 1): 1, (0, 0): -1}, 1, 5, 'disc'))
        self.assertEqual((sign['left'], sign['right'], sign['cases']), (-2, 2, [[-1, 2], [0, 5], [1, 2]]))
        for x, p in sign['cases']:
            self.assertTrue(at(sign['G'], x) < 0 and at(sign['D'], x) <= 0)
            self.assertFalse(any(at(F, x, y) % p == 0 for y in range(p)))
        # With the point (1, 1), the same H no longer closes.
        self.assertIsNone(identity.search(curve({**EXCLUDED, '': 7}), budget=3000))

    def test_higher_degree(self):
        # On the quintic the 22nd candidate is H = y + x^2 - x with d = 3. Between the cuts G is
        # negative at x = 0 alone, where the equation has no y modulo 2.
        plan = identity.search(curve(QUINTIC), budget=100)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 1, (2, 0): 1, (1, 0): -1}, 3, 22))
        self.assertEqual((plan['sign']['kind'], plan['sign']['fibres']), ('fibres', [[0, 2]]))
        # On the sextic H = y + 1 takes its sign from the discriminant, which has degree 12.
        plan = identity.search(curve(SEXTIC), budget=100)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 1, (0, 0): 1}, 1, 4))
        self.assertEqual((plan['sign']['kind'], len(plan['sign']['D'])), ('disc', 13))
        # On the octic the norm of a quadratic H has degree 16, past the limit of 12. The 26th
        # candidate is the linear H = y + 2x^2 with d = -2, which needs no sign.
        plan = identity.search(curve(OCTIC), budget=100)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 1, (2, 0): 2}, -2, 26))
        # y^3 + y^2 + xy - 2 = x^5 has the point (1, 1), and y^3 + 2xy + y + 2x = x^6 and
        # x^8 + y^3 - y^2 = 0 the point (0, 0).
        self.assertIsNone(identity.search(curve({**QUINTIC, '': -2}), budget=1000))
        self.assertIsNone(identity.search(curve({t: c for t, c in SEXTIC.items() if t}), budget=1000))
        self.assertIsNone(identity.search(curve({t: c for t, c in OCTIC.items() if t}), budget=1000))
        # From Python the search takes any degree: on y^3 + 3 = x^10 the fourth candidate is
        # H = y + 1 with d = -2. A claim comes through a reader that takes total degree at most
        # eight, so this one has no seed, written as a power or as a product. No Lean test
        # covers a proof at a degree above eight.
        plan = identity.search(curve({'aaa': 1, 'bbbbbbbbbb': -1, '': 3}), budget=100)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 1, (0, 0): 1}, -2, 4))
        cube = ['+', ['^', ['var', 1], 3], 3]
        for tenth in (['^', ['var', 0], 10], ['*', ['^', ['var', 0], 5], ['^', ['var', 0], 5]]):
            self.assertIsNone(identity.discover([['-', cube, tenth]]))

    def test_pair(self):
        # No single identity settles y^3 + xy = x^4 + x + 4 within 3000 candidates. Modulo 8,
        # H = y - 1 with d = 3, whose sign needs the discriminant, settles the solutions with
        # y even, and H = 2y + 4x + 3 with d = 6 settles those with y odd: the paper's pair.
        F = curve(R2C3)
        plan = identity.search(F, budget=3000)
        self.assertEqual((plan['cover'], plan['l'], plan['m'], plan['tried']), (True, 2, 8, 2693))
        self.assertEqual(plan['first']['H'], {(0, 1): 1, (0, 0): -1})
        self.assertEqual(plan['first']['sign']['kind'], 'disc')
        self.assertEqual(plan['second']['H'], {(0, 1): 2, (1, 0): 4, (0, 0): 3})
        self.assertEqual((plan['first']['d'], plan['second']['d']), (3, 6))
        parts = [(sub['H'], next(loc['rs'] for loc in sub['residues']['locs'] if loc['l'] == 2))
                 for sub in (plan['first'], plan['second'])]
        for x, y in identity.solutions(F, 8):
            self.assertTrue(any(identity.value(H, x, y, 8) in rs for H, rs in parts))
        self.assertEqual(parts[1][1], [3, 5])
        # y^3 + xy = x^4 + x has the point (0, 0): no pair closes.
        self.assertIsNone(identity.search(curve({'aaa': 1, 'ab': 1, 'bbbb': -1, 'b': -1}), budget=3000))

    def test_lineup(self):
        # Linear and quadratic H by height for the first 150,000 candidates, then the linear H
        # alone up to height 32. Those of height 18 all come before, so the rest start at 19.
        lineup = list(identity.lineup())
        self.assertEqual((len(lineup), len(set(map(str, lineup)))), (identity.BUDGET, identity.BUDGET))
        self.assertEqual(lineup[:identity.BOTH], list(islice(identity.candidates(), identity.BOTH)))
        rest = lineup[identity.BOTH:]
        self.assertTrue(all(len(cand) == 2 for cand in rest))
        heights = [cand[0] + sum(map(abs, cand[1])) for cand in rest]
        self.assertEqual((heights[0], heights[-1], heights == sorted(heights)), (19, 32, True))

    def test_linear_continuation(self):
        self.addCleanup(setattr, identity, 'BOTH', identity.BOTH)
        self.addCleanup(setattr, identity, 'REACH', identity.REACH)
        self.addCleanup(setattr, identity, 'lineup', identity.lineup)
        # With the first stretch cut to 100 candidates and the rest to height 12, the linear
        # H = y + x^2 + 4 of Proposition 6 is the 297th candidate and no longer the 359th.
        identity.BOTH, identity.REACH = 100, 12
        self.assertEqual(len(list(identity.lineup())), 6468)
        plan = identity.search(curve(PROP6))
        self.assertEqual((plan['H'], plan['tried']), ({(0, 1): 1, (2, 0): 1, (0, 0): 4}, 297))
        self.assertIsNone(identity.search(curve(PROP6), budget=296))
        # Both identities of the pair for y^3 + xy = x^4 + x + 4 are linear. Past the first
        # stretch the search returns a pair as soon as it is complete.
        plan = identity.search(curve(R2C3))
        self.assertEqual((plan['cover'], plan['tried']), (True, 1681))
        # With the point (0, 0) nothing closes, and the candidates run out.
        self.assertIsNone(identity.search(curve({'aaa': 1, 'ab': 1, 'bbbb': -1, 'b': -1})))
        # A search that holds a pair at the end of the first stretch stops there.
        identity.BOTH, identity.REACH, drawn, lineup = 3000, 32, [], identity.lineup
        identity.lineup = lambda: (drawn.append(cand) or cand for cand in lineup())
        plan = identity.search(curve(R2C3))
        self.assertEqual((plan['tried'], len(drawn)), (2693, 3001))

    def test_screen_keeps_the_true_d(self):
        F = curve(PROP6)
        r = identity.norm(identity.parts(F), (1, [-2, -2], [3, 0, 4]))
        table = identity.table()
        self.assertIn(1, table.members(identity.allowed(r, table)))

    def test_screen_of_a_long_norm(self):
        # No norm on a quartic has degree above 12, and on a curve of degree seven a quadratic H
        # has one of degree 14. The screen reads every term of it: r = U^2 + 3V^2 keeps d = 3.
        U, V = [1, 1, 0, 0, 0, 0, 0, 1], [2, 0, 0, 1]
        r = identity.add(identity.mul(U, U), identity.scale(identity.mul(V, V), 3))
        self.assertEqual(len(r), 15)
        table = identity.table()
        self.assertEqual(table.members(identity.allowed(r, table)), [3])

    def test_soluble_curve(self):
        # y^3 - y = x^4 + 2x has the point (0, 0): Proposition 6's H no longer closes.
        F = curve({'aaa': 1, 'a': -1, 'bbbb': -1, 'b': -2})
        self.assertIsNone(identity.certificate(F, identity.parts(F), (1, [-2, -2], [3, 0, 4]),
                                               identity.table().ds))
        self.assertIsNone(identity.search(F, budget=2000))

    def test_bounded_factorization_and_dynamic_strip_exponent(self):
        import quadratic_identity_emit as qi_emit
        self.assertEqual(identity.factor(644950080), [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 17, 4391])
        with self.assertRaises(ValueError):
            identity.factor(1000000007 * 1000000009, rho_steps=1)
        with self.assertRaises(ValueError):
            identity.factor(1000000007, max_prime=1000)
        # Oversized prime factors are declined cleanly instead of crashing discovery.
        self.addCleanup(setattr, identity, 'MAX_PRIME', identity.MAX_PRIME)
        identity.MAX_PRIME = 4000
        F = curve(SWEPT)
        self.assertIsNone(identity.certificate(F, identity.parts(F), SWEPT_H, [3]))
        # Strip exponent tracks the valuation in each branch rather than a hardcoded 8.
        plan = dict(d=1, residues=dict(
            k=4, split=False,
            locs=[dict(l=2, c=2, m=2048, rs=[512], groups=[[9, 1]])],
            combos=[dict(pick=[[9, 1]], s=512, rs=[3])],
        ))
        lines = qi_emit._cases(plan)
        self.assertTrue(any('.strip hp hJ hT [2] 9 ' in line for line in lines))

    def test_solutions_cache_is_bounded(self):
        self.addCleanup(setattr, identity, 'SOLUTIONS_CACHE', identity.SOLUTIONS_CACHE)
        self.addCleanup(identity._SOLUTIONS.clear)
        identity._SOLUTIONS.clear()
        identity.SOLUTIONS_CACHE = 3
        F = curve(PROP6)
        for m in (2, 3, 4, 5, 6):
            identity.solutions(F, m)
        self.assertEqual(len(identity._SOLUTIONS), 3)


@unittest.skipUnless(all(shutil.which(x, path=tool_env()['PATH']) for x in
                         ('lean', 'leanexport', 'nanoda_bin')), 'requires both proof checkers')
class IdentityProofs(unittest.TestCase):
    def setUp(self):
        self.budget = identity.BUDGET
        identity.BUDGET = 20000

    def tearDown(self):
        identity.BUDGET = self.budget

    def test_linear_continuation(self):
        # Proposition 6 with the first stretch cut to 100 candidates: its H is then found among
        # the linear H that follow, as the 297th candidate.
        self.addCleanup(setattr, identity, 'BOTH', identity.BOTH)
        self.addCleanup(setattr, identity, 'REACH', identity.REACH)
        identity.BOTH, identity.REACH = 100, 12
        cases = {
            'prop6': '∀ x y : ℤ, y^3-y=x^4+2*x-2 → False',
            # Witness (0, 0).
            'control': '∀ x y : ℤ, y^3-y=x^4+2*x → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        self.assertEqual(report['results']['prop6']['status'], 'PROVED')
        self.assertEqual(report['results']['prop6']['seed']['plan']['tried'], 297)
        self.assertNotEqual(report['results']['control']['status'], 'PROVED')

    def test_proposition_six(self):
        cases = {
            'prop6': '∀ x y : ℤ, y^3-y=x^4+2*x-2 → False',
            # Witness (0, 0).
            'control': '∀ x y : ℤ, y^3-y=x^4+2*x → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        self.assertEqual(report['results']['prop6']['status'], 'PROVED')
        self.assertEqual(report['results']['prop6']['seed']['method'], 'quadratic_identity')
        self.assertNotEqual(report['results']['control']['status'], 'PROVED')

    def test_large_sweep(self):
        # The identity of test_swept_primes is far down the order, so here the search is that
        # candidate alone. Lean sweeps 5, 17 and 4391.
        def only(F, budget=None):
            plan = identity.certificate(F, identity.parts(F), SWEPT_H, [3])
            return plan and dict(plan, tried=1)
        self.addCleanup(setattr, identity, 'search', identity.search)
        identity.search = only
        cases = {
            'swept': '∀ x y : ℤ, x^4+x+y^3+2*y^2+2 = 0 → False',
            # Witness (0, 0).
            'control': '∀ x y : ℤ, x^4+x+y^3+2*y^2 = 0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        self.assertEqual(report['results']['swept']['status'], 'PROVED')
        self.assertEqual(report['results']['swept']['seed']['plan']['bad'], [5, 17, 4391])
        self.assertNotEqual(report['results']['control']['status'], 'PROVED')

    def test_sign_and_pair(self):
        identity.BUDGET = 3000
        cases = {
            'sign': '∀ x y : ℤ, y^3+y^2-y=x^4+x+2 → False',
            'pair': '∀ x y : ℤ, y^3+x*y=x^4+x+4 → False',
            'excluded': '∀ x y : ℤ, y^3-y^2-2*x*y-6*y=x^4-2*x-2 → False',
            # Witnesses (0, 0) and (1, 1).
            'control': '∀ x y : ℤ, y^3+x*y=x^4+x → False',
            'shifted': '∀ x y : ℤ, y^3-y^2-2*x*y-6*y=x^4-2*x-7 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        results = report['results']
        for key in ('sign', 'pair', 'excluded'):
            self.assertEqual(results[key]['status'], 'PROVED')
            self.assertEqual(results[key]['seed']['method'], 'quadratic_identity')
        self.assertTrue(results['pair']['seed']['plan']['cover'])
        # The first H of the pair and the excluded curve's H take their sign from the discriminant.
        self.assertEqual(results['pair']['seed']['plan']['first']['sign']['kind'], 'disc')
        self.assertEqual(len(results['excluded']['seed']['plan']['sign']['cases']), 3)
        for key in ('control', 'shifted'):
            self.assertNotEqual(results[key]['status'], 'PROVED')

    def test_higher_degree(self):
        identity.BUDGET = 1000
        cases = {
            # c of degree five: a sign through one empty fibre, a quadratic H and a pair.
            'fibre': '∀ x y : ℤ, y^3+y^2+x*y-3 = x^5 → False',
            'quadratic': '∀ x y : ℤ, y^3-y^2-x*y+2*x+3 = x^5 → False',
            'pair': '∀ x y : ℤ, y^3+y^2+x*y+3 = x^5 → False',
            # c of degree six: a sign from the discriminant, d = 21 with classes at 2, 3 and 7,
            # and a sweep modulo 19.
            'disc': '∀ x y : ℤ, y^3+2*x*y+y+2*x+1 = x^6 → False',
            'linear': '∀ x y : ℤ, y^3+y^2-3 = x^6 → False',
            'sweep': '∀ x y : ℤ, y^3-y^2+y+2*x+1 = x^6 → False',
            # c of degree eight, where the linear H are left: H = y + 2x^2 with d = -2, which
            # needs no sign, a sign from the discriminant, which has degree 16, a sign of the
            # kind 'linear' with d = 2, and a sweep modulo 3.
            'octic': '∀ x y : ℤ, x^8+y^3-y^2+4 = 0 → False',
            'octic_disc': '∀ x y : ℤ, y^3+2*x*y+y+2*x+1 = x^8 → False',
            'octic_linear': '∀ x y : ℤ, y^3+y^2+y+4 = x^8 → False',
            'octic_sweep': '∀ x y : ℤ, x^8+y^3-y^2-y+3 = 0 → False',
            # Witnesses (1, 1) and, for the other three, (0, 0).
            'quintic_control': '∀ x y : ℤ, y^3+y^2+x*y-2 = x^5 → False',
            'sextic_control': '∀ x y : ℤ, y^3+2*x*y+y+2*x = x^6 → False',
            'octic_control': '∀ x y : ℤ, x^8+y^3-y^2 = 0 → False',
            'octic_disc_control': '∀ x y : ℤ, y^3+2*x*y+y+2*x = x^8 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        results = report['results']
        plans = {}
        for key in ('fibre', 'quadratic', 'pair', 'disc', 'linear', 'sweep', 'octic', 'octic_disc',
                    'octic_linear', 'octic_sweep'):
            self.assertEqual(results[key]['status'], 'PROVED')
            self.assertEqual(results[key]['seed']['method'], 'quadratic_identity')
            plans[key] = results[key]['seed']['plan']
        self.assertEqual(plans['fibre']['sign']['fibres'], [[0, 2]])
        self.assertEqual(plans['quadratic']['sign']['kind'], 'quadratic')
        self.assertEqual((plans['pair']['cover'], plans['pair']['m']), (True, 32))
        self.assertEqual(plans['disc']['sign']['kind'], 'disc')
        self.assertEqual((plans['linear']['d'], plans['linear']['sign']['kind']), (21, 'linear'))
        self.assertEqual(plans['sweep']['bad'], [19])
        self.assertEqual((plans['octic']['d'], plans['octic']['tried']), (-2, 26))
        plan = plans['octic_disc']
        self.assertEqual((plan['d'], plan['tried'], plan['sign']['kind']), (1, 4, 'disc'))
        self.assertEqual(len(plan['sign']['D']), 17)
        plan = plans['octic_linear']
        self.assertEqual((plan['d'], plan['tried'], plan['sign']['kind']), (2, 17, 'linear'))
        plan = plans['octic_sweep']
        self.assertEqual((plan['d'], plan['tried'], plan['bad']), (-2, 193, [3]))
        for key in ('quintic_control', 'sextic_control', 'octic_control', 'octic_disc_control'):
            self.assertNotEqual(results[key]['status'], 'PROVED')

    def test_cubic_and_quadratic_in_y_curves(self):
        cases = {
            # Last remaining Table 7.3 curve (quadratic in y -> Z = 2y - x, sum_pos).
            't73_r3c3': '∀ x y : ℤ, y^2 - x*y = x^3 - 3 → False',
            't73_r3c3_ctrl': '∀ x y : ℤ, y^2 - x*y = x^3 → False',
            # Table 7.5 curves: quadratic-in-y (t75_r3c3) and degree-3 cubic (t75_r4c1).
            't75_r3c3': '∀ x y : ℤ, x^4 - 2*y^2 + x - 4 = 0 → False',
            't75_r3c3_ctrl': '∀ x y : ℤ, x^4 - 2*y^2 + x = 0 → False',
            't75_r4c1': '∀ x y : ℤ, x^3 + x^2*y + y^3 - x + y + 1 = 0 → False',
            't75_r4c1_ctrl': '∀ x y : ℤ, x^3 + x^2*y + y^3 - x + y = 0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual(
            {k: r['status'] for k, r in rows.items()},
            {
                't73_r3c3': 'PROVED', 't73_r3c3_ctrl': 'UNKNOWN',
                't75_r3c3': 'PROVED', 't75_r3c3_ctrl': 'UNKNOWN',
                't75_r4c1': 'PROVED', 't75_r4c1_ctrl': 'UNKNOWN',
            },
        )
        for k in ('t73_r3c3', 't75_r3c3', 't75_r4c1'):
            self.assertEqual(rows[k]['seed']['method'], 'quadratic_identity')
