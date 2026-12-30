"""A linked pair of quadratic identities on a cubic curve in y, and the Hilbert symbol of its values."""
from decimal import Decimal
from fractions import Fraction
from itertools import product
import json
from math import gcd
from pathlib import Path
import shutil
import tempfile
import types
import unittest
from unittest import mock

import theorems
from theorems import search, tool_env
import compose
import linked_identity as linked
import quadratic_identity as identity
import registry

TOOLS = ('lean', 'leanexport', 'nanoda_bin')
# x^4 + xy + y^3 + y^2 - 3 = 0 with x = a and y = b: E1632241_8 of Grechuk and Go, in the batch
# of the second held-out test that was run first. Their proof links H1 = 2x - y + 1 and
# H2 = -5x - 2y + 8.
LINKED = {'aaaa': 1, 'ab': 1, 'bbb': 1, 'bb': 1, '': -3}
H1, H2 = (-1, [1, 2]), (-2, [8, -5])
# No curves of the paper. x^4 + x^2 + x + y^3 + y^2 - xy + 1 = 0: both values of its pair are
# negative, so the symbol at infinity is -1, and no odd prime is left.
NEGATIVE = {'aaaa': 1, 'aa': 1, 'a': 1, 'bbb': 1, 'bb': 1, 'ab': -1, '': 1}
# x^4 + x^2 + y^3 - y^2 + xy + 3 = 0: the symbol is -1 at 3, read modulo 9, and 3 is the one
# odd prime.
THREE = {'aaaa': 1, 'aa': 1, 'bbb': 1, 'bb': -1, 'ab': 1, '': 3}
# x^4 + 2x + y^3 - y^2 + xy - 2y + 5 = 0: the symbol is -1 at 2, read modulo 32.
TWO = {'aaaa': 1, 'a': 2, 'bbb': 1, 'bb': -1, 'ab': 1, 'b': -2, '': 5}
# x^4 + y^3 - 2y - 3 = 0: the symbol is -1 at 2, read modulo 16, and 13 and 23 are left. Its
# search meets 300 square roots modulo a norm, some with coefficients near 4,000 over 689.
# Rounded from the roots of the norm in floats, 78 of them were lost and two machines found
# two different pairs.
EXACT = {'aaaa': 1, 'bbb': 1, 'b': -2, '': -3}
# x^4 - 2x^2 - 2x + y^3 - 2y^2 + y = 0 has the point (0, 1), and -y + 6x^2 + 2x + 4 and -y + 2
# are a complete pair on it.
POINT = {'aaaa': 1, 'aa': -2, 'a': -2, 'bbb': 1, 'bb': -2, 'b': 1}
PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
PENCIL = [(lam, mu) for lam in (1, 2, 3) for mu in (-3, -2, -1, 1, 2, 3) if gcd(lam, mu) == 1]


def curve(poly):
    return linked.curve(poly)[3]


def soluble(poly):
    """The curve without its constant, which has the point (0, 0)."""
    return {term: c for term, c in poly.items() if term}


def at(p, x, y=0):
    if isinstance(p, list):
        return sum(c * x ** i for i, c in enumerate(p))
    return sum(c * x ** i * y ** j for (i, j), c in p.items())


def symbol(p, a, b):
    """The Hilbert symbol of two integers at p, or at infinity for p = 0, from their residues."""
    if p == 0:
        return -1 if a < 0 and b < 0 else 1
    m = p ** 12
    return linked.two_at(12, a % m, b % m) if p == 2 else linked.odd_at(p, 12, a % m, b % m)


class Symbols(unittest.TestCase):
    def test_known_values(self):
        # -1 is no sum of two squares in the 2-adic numbers, and 2 is no square modulo 5.
        self.assertEqual(symbol(2, -1, -1), -1)
        self.assertEqual(symbol(2, 2, 5), -1)
        self.assertEqual(symbol(5, 5, 2), -1)
        self.assertEqual(symbol(7, 7, 2), 1)
        # (3, 3) at 3 is the symbol of -1.
        self.assertEqual(symbol(3, 3, 3), -1)
        self.assertEqual(symbol(5, 5, 5), 1)

    def test_product_formula(self):
        # Over the places of Q the symbols of two nonzero integers multiply to 1. A wrong sign
        # in any of the three formulas breaks this for some pair.
        for a, b in product(range(-40, 41), repeat=2):
            if a and b:
                places = [0, 2] + [p for p in PRIMES if a * b % p == 0]
                total = 1
                for p in places:
                    total *= symbol(p, a, b)
                self.assertEqual(total, 1, (a, b))

    def test_open_residues(self):
        # A residue that is zero modulo the power leaves the symbol open unless the other is a
        # unit square. At 2 a unit is known modulo 8 only when three more bits are left.
        self.assertEqual(linked.odd_at(3, 2, 0, 2), 0)
        self.assertEqual(linked.odd_at(3, 2, 0, 1), 1)
        self.assertEqual(linked.two_at(3, 4, 3), 0)
        self.assertEqual(linked.two_at(5, 4, 3), 1)
        # A cofactor settles what the value leaves open: here A = 0, T_A = 2 and B = 2 modulo 9.
        self.assertTrue(linked.settled(3, 2, 1, 0, 2, 2, 5))
        self.assertFalse(linked.settled(3, 2, -1, 0, 2, 2, 5))
        # A cofactor that is zero says nothing.
        self.assertFalse(linked.settled(3, 2, 1, 0, 2, 0, 5))


class Pairs(unittest.TestCase):
    def test_authors_pair(self):
        F = curve(LINKED)
        plan = linked.certificate(F, linked.parts(F), H1, H2)
        # d1 = -3*H2 and d2 = 3*H1, with U1 = 3x^2 + 12x + 3 and V1 = 1.
        self.assertEqual(plan['c'], [-3, 3])
        self.assertEqual((plan['R'][0], plan['C'][0]), ([9, 36, 9], [3]))
        # The Bezout constants are 3 and 84 and the cross constant is 3*37^2, so the symbol is
        # 1 outside 2, 3, 7 and 37. It is -1 at 3 and 1 at the other three and at infinity.
        self.assertEqual((plan['N'], plan['cross']), ([3, -84], -9 * 3 * 37 ** 2))
        self.assertEqual((plan['primes'], plan['exponent']), ([3, 7, 37], 5))
        self.assertEqual(plan['local'], [[2, 3, 1], [3, 2, -1], [7, 1, 1], [37, 1, 1]])
        self.assertEqual(plan['inf'], 1)
        # Every identity that Lean checks holds as a polynomial identity.
        for x, y in product(range(-3, 4), repeat=2):
            f = at(F, x, y)
            a, b, ta, tb = (at(plan[key], x, y) for key in ('A', 'B', 'TA', 'TB'))
            r, c = [at(p, x) for p in plan['R']], [at(p, x) for p in plan['C']]
            self.assertEqual(a * ta, r[0] ** 2 - b * c[0] ** 2 + at(plan['k'][0], x, y) * f)
            self.assertEqual(b * tb, r[1] ** 2 - a * c[1] ** 2 + at(plan['k'][1], x, y) * f)
            for i in range(2):
                self.assertEqual(at(plan['E'][i], x) * r[i] + at(plan['G'][i], x) * c[i], plan['N'][i])
            self.assertEqual(at(plan['l'], x, y) * a + at(plan['m'], x, y) * b,
                             plan['cross'] + at(plan['n'], x, y) * f)

    def test_signs(self):
        # H1 > 0 beyond x = -5 and x = 1. Between them G and the norm are positive at -2, and
        # no point lies over the other four x, modulo 2, 17, 3 and 2.
        F = curve(LINKED)
        first, second = linked.certificate(F, linked.parts(F), H1, H2)['signs']
        self.assertEqual((first['left'], first['right']), (-5, 1))
        self.assertEqual(first['cases'], [[-4, 2], [-3, 17], [-2, 0], [-1, 3], [0, 2]])
        for x0, p in first['cases']:
            if p:
                self.assertTrue(all(at(F, x0, y) % p for y in range(p)))
            else:
                self.assertTrue(at(first['G'], x0) >= 0 and at(first['r'], x0) > 0)
        self.assertEqual((second['left'], second['right']), (1, 7))
        self.assertEqual([p for _, p in second['cases']], [0] * 5)

    def test_scan_limit(self):
        # Lean reads every residue pair modulo 37, 1,369 of them. A limit below that leaves the
        # pair, and so does a prime whose square is above the default limit.
        F = curve(LINKED)
        self.assertIsNone(linked.certificate(F, linked.parts(F), H1, H2, limit=1368))
        self.assertIsNotNone(linked.certificate(F, linked.parts(F), H1, H2, limit=1369))
        self.assertLess(199 ** 2, linked.SCAN)
        self.assertGreater(211 ** 2, linked.SCAN)

    def test_found_from_the_equation(self):
        F = curve(LINKED)
        plan = linked.search(F)
        # The seed is H1 and its partner H2, so the pair comes out in the other order.
        self.assertEqual(plan['P'], [linked.as_H(H2), linked.as_H(H1)])
        self.assertEqual(plan['c'], [3, -3])
        self.assertEqual(plan['local'], [[2, 3, 1], [3, 2, -1], [7, 1, 1], [37, 1, 1]])
        for poly, c, local, inf in ((NEGATIVE, [2, 2], [[2, 5, 1]], -1),
                                    (THREE, [-1, 3], [[2, 3, 1], [3, 2, -1]], 1),
                                    (TWO, [-2, 2], [[2, 5, -1], [5, 1, 1], [7, 1, 1]], 1),
                                    (EXACT, [-1, 2], [[2, 4, -1], [13, 1, 1], [23, 1, 1]], 1)):
            plan = linked.search(curve(poly))
            self.assertEqual((plan['c'], plan['local'], plan['inf']), (c, local, inf))
            total = inf
            for _, _, eps in local:
                total *= eps
            self.assertEqual(total, -1)

    def test_same_pair_on_every_machine(self):
        # The search reads the roots of a norm in floats only to start from. Their order and
        # their last digits, which differ from one machine to the next, change no plan.
        real = linked.roots
        for poly in (LINKED, EXACT):
            plan = linked.search(curve(poly))
            with mock.patch.object(linked, 'roots', lambda p: [w * (1 + 3e-13) + 2e-13j for w in real(p)][::-1]):
                self.assertEqual(linked.search(curve(poly)), plan)

    def test_soluble_controls(self):
        # Without its constant each curve has the point (0, 0), and no pair is left.
        for poly in (LINKED, NEGATIVE, THREE, TWO, EXACT):
            self.assertIsNone(linked.search(curve(soluble(poly))))
        # The pair of the authors has no identity there.
        F = curve(soluble(LINKED))
        self.assertIsNone(linked.certificate(F, linked.parts(F), H1, H2))
        self.assertEqual(linked.identities(F, linked.parts(F), H1, H2), [])

    def test_soluble_pair(self):
        # A curve with a point can have a complete pair: both identities, both signs, and
        # every symbol read from the residues. The symbols then multiply to 1, as the product
        # formula says they must, and the pair proves nothing.
        F = curve(POINT)
        abc = linked.parts(F)
        self.assertEqual(at(F, 0, 1), 0)
        first, second = (-1, [4, 2, 6]), (-1, [2])
        (one,), (two,) = linked.identities(F, abc, first, second), linked.identities(F, abc, second, first)
        self.assertEqual((one['c'], two['c']), (-1, -1))
        self.assertTrue(linked.sign(F, abc, first) and linked.sign(F, abc, second))
        # The constants are 36, 1 and 2*3^6, so 2 and 3 are the primes, and A, B > 0.
        self.assertEqual(linked.cross(F, abc, first, second)['N'], 2 * 3 ** 6)
        A, B = linked.scaled(linked.as_H(first), 1), linked.scaled(linked.as_H(second), 1)
        symbols = [linked.local_symbol(F, p, A, B, one['T'], two['T']) for p in (2, 3)]
        self.assertEqual(symbols, [(5, 1), (1, 1)])
        self.assertIsNone(linked.certificate(F, abc, first, second))
        self.assertIsNone(linked.search(F))

    def test_scope(self):
        # A seed is a line whose norm is a quartic, so c of degree five has none, and the
        # search does not read c of degree three. The pencils hold lines alone, so a pair with
        # a partner of degree two in y is not found.
        quintic = curve({'aaaaa': 1, 'ab': 1, 'bbb': 1, 'bb': 1, '': -3})
        self.assertEqual(list(linked.seeds(linked.parts(quintic))), [])
        self.assertIsNone(linked.search(quintic))
        cubic = {'aaa': 1, 'ab': 1, 'bbb': 1, 'bb': 1, '': -3}
        self.assertIsNone(linked.discover([compose.tree(cubic, {'a': 0, 'b': 1})]))

    def test_square_roots(self):
        def exact(r, h, found):
            for gamma, U in found:
                self.assertEqual(linked.divmod_(linked.add(linked.mul(U, U), linked.scale(h, gamma), -1), r)[1], [])
                self.assertGreater(U[-1], 0)
            self.assertEqual(found, sorted(found, key=lambda root: (abs(root[0]), root[0] < 0, root[1])))
        # Modulo x^2 - 2, 3^2 = 3*3 and (3x)^2 = 6*3. Modulo (x^2 - 1)(x^2 - 4) the number 1
        # has a square root for each choice of signs at the four roots: eight up to sign.
        self.assertEqual(linked.square_roots([-2, 0, 1], [3]), [(3, [3]), (6, [0, 3])])
        self.assertEqual(linked.square_roots([-2, 0, 1], [3], {6, -3}), [(6, [0, 3])])
        split = linked.square_roots([4, 0, -5, 0, 1], [1])
        self.assertEqual(len(split), 8)
        self.assertIn((1, [1]), split)
        exact([4, 0, -5, 0, 1], [1], split)
        # A root modulo a norm of degree six, from the search of EXACT. Rounded from the
        # roots of the norm in floats it is lost.
        r, h = [-1860618, 0, 2723100, 0, -1328401, 0, 216000], [-122, 0, 60]
        U = [Fraction(52480, 13), 0, Fraction(-2685603, 689), 0, Fraction(648000, 689)]
        found = linked.square_roots(r, h)
        self.assertEqual(found, [(1, U)])
        exact(r, h, found)
        # h = x^2 - 2 divides this norm, also from that search, so a square root of h is 0 at
        # two of the six roots. U is then a multiple of h, and is read at the other four.
        shared = ([-24, 0, -8, 0, 8, 0, 1], [-2, 0, 1])
        both = [(-2, [-2, 0, Fraction(2, 3), 0, Fraction(1, 6)]), (-26, [-6, 0, Fraction(8, 3), 0, Fraction(1, 6)])]
        self.assertEqual(linked.square_roots(*shared), both)
        # The same at the root 0, where no size tells a zero of h from a root that is only
        # near: shared with h = 11x^2 and with x^2, and not shared with 1, which has sixteen
        # square roots modulo x(x^2 - 1)(x^2 - 4). A multiple of r has none but 0.
        self.assertEqual(linked.square_roots([0, -2, -1, 1, 1], [0, 0, 11]), [(11, [0, 11])])
        self.assertEqual(linked.square_roots([0, 4, 0, -5, 0, 1], [0, 0, 1]), [(1, [0, *V]) for _, V in split])
        sixteen = linked.square_roots([0, 4, 0, -5, 0, 1], [1])
        self.assertEqual(len(sixteen), 16)
        exact([0, 4, 0, -5, 0, 1], [1], sixteen)
        self.assertEqual(linked.square_roots([4, 0, -5, 0, 1], [4, 0, -5, 0, 1]), [])
        self.assertEqual(linked.square_roots([4, 0, -5, 0, 1], []), [])
        # The float roots only say where the refinement starts: their order and their last
        # digits change nothing. Nor do the digits kept or the test of closeness.
        real = linked.roots
        for order in (lambda z: z[::-1], lambda z: z[2:] + z[:2], lambda z: [w * (1 + 3e-13) + 2e-13j for w in z]):
            with mock.patch.object(linked, 'roots', lambda p: order(real(p))):
                self.assertEqual(linked.square_roots(r, h), found)
                self.assertEqual(linked.square_roots([4, 0, -5, 0, 1], [1]), split)
                self.assertEqual(linked.square_roots(*shared), both)
        for digits, near in ((50, -25), (160, -120)):
            with mock.patch.multiple(linked, DIGITS=digits, NEAR=Decimal(10) ** near):
                self.assertEqual(linked.square_roots(r, h), found)
                self.assertEqual(linked.square_roots(*shared), both)
        # Nothing is read from a norm with a repeated root, from roots that fall together, or
        # when the arithmetic fails.
        self.assertEqual(linked.square_roots([1, 2, 1], [1, 1]), [])
        with mock.patch.object(linked, 'roots', lambda p: [real(p)[0]] * 6):
            self.assertEqual(linked.square_roots(r, h), [])
        with mock.patch.object(linked, 'roots', side_effect=ZeroDivisionError):
            self.assertEqual(linked.square_roots(r, h), [])

    def test_seed_squares(self):
        F = curve(LINKED)
        abc = linked.parts(F)
        seeds = list(linked.seeds(abc))
        self.assertEqual(seeds[19], (H1, [-1, 11, 18, 8, 1]))
        squares = linked.seed_squares(seeds[19][1])
        self.assertEqual(len(squares), 7)
        # U = x^2 + 4x + 1 is the U1 of the authors over 3, and its square is 2 - 3x there.
        self.assertIn(([1, 4, 1, 0], [2, -3]), squares)
        for U, W in squares:
            rest = linked.divmod_(linked.mul(U, U), seeds[19][1])[1]
            self.assertLess(len(W), 4)
            self.assertEqual(gcd(*W), 1)
            # U^2 is a multiple of W modulo the norm.
            self.assertEqual(linked.trim([c * W[0] - rest[0] * w for c, w in zip(rest, W)]), [])
            self.assertEqual(len(rest), len(W))

    def test_screen(self):
        # The seed H1 has 7 squares and each pencil 16 members. The screen leaves two of the
        # 112, and they are the two that an identity links to H1: H2 and -3y + 9x + 1.
        F = curve(LINKED)
        abc = linked.parts(F)
        seed, r = list(linked.seeds(abc))[19]
        left, linked_to = [], []
        for _, W in linked.seed_squares(r):
            kept = linked.screened(abc, {}, seed, W, PENCIL)
            left += [linked.member(abc, seed, W, lam, mu) for lam, mu in kept]
            for lam, mu in PENCIL:
                partner = linked.member(abc, seed, W, lam, mu)
                if partner and linked.identities(F, abc, partner, seed):
                    linked_to.append(partner)
                    self.assertIn((lam, mu), kept)
        self.assertEqual(left, [H2, (-3, [1, 9])])
        self.assertEqual(linked_to, left)

    def test_screen_leaves_the_constants(self):
        # The screen also says which constants an identity of a partner can have. Every
        # identity the search asks for with those constants is every identity there is.
        real, asked = linked.identities, []

        def both(F, abc, cand, other, gammas=None):
            found = real(F, abc, cand, other, gammas)
            if gammas is not None:
                asked.append(len(found))
                self.assertEqual(found, real(F, abc, cand, other))
            return found
        with mock.patch.object(linked, 'identities', both):
            self.assertIsNone(linked.search(curve(soluble(LINKED))))
            self.assertIsNotNone(linked.search(curve(TWO)))
        self.assertGreater(len(asked), 10)
        self.assertGreater(sum(map(bool, asked)), 5)

    def test_seed_and_proof_text(self):
        seed = linked.discover([compose.tree(LINKED, {'a': 0, 'b': 1})])
        self.assertEqual((seed['method'], seed['variables'], seed['args']), ('linked_identity', 'ab', [0, 1]))
        plan = json.loads(json.dumps(seed['plan']))
        self.assertEqual((plan['x'], plan['y']), ('a', 'b'))
        self.assertEqual(plan['P'], [{'b': -2, '': 8, 'a': -5}, {'b': -1, '': 1, 'a': 2}])
        prop, proof = linked.emit(seed['poly'], seed['variables'], plan)
        self.assertTrue(prop.startswith('∀ a b : ℤ, '))
        self.assertIn('Adynatos.LinkedIdentity.pair [3, 7, 37] 5', proof)
        self.assertIn('Adynatos.LinkedIdentity.odd_symbol 37 1 37 (1)', proof)
        self.assertIn('Adynatos.LinkedIdentity.two_symbol 3 8 (1)', proof)
        # Each tactic names what it uses, and the kernel reads the residues at the four places.
        self.assertNotRegex(proof, r'simp_all|interval_cases|native_decide')
        self.assertNotRegex(proof, r'\b(n?linarith|simp)\b(?!\s+only\b)')
        self.assertIn('linarith only [pos1]', proof)
        self.assertIn('linarith only [pos2]', proof)
        self.assertEqual(proof.count('List.length_nil]; decide +kernel) eq'), len(plan['local']))
        # The letters follow the claim. When it names the cubic variable first, y = a and
        # x = b, and the pair is the same.
        swapped = {'aaa': 1, 'aa': 1, 'ab': 1, 'bbbb': 1, '': -3}
        other = linked.discover([compose.tree(swapped, {'a': 0, 'b': 1})])['plan']
        self.assertEqual((other['x'], other['y'], other['local']), ('b', 'a', plan['local']))
        self.assertEqual(other['P'], [{'a': -2, '': 8, 'b': -5}, {'a': -1, '': 1, 'b': 2}])
        # Nothing to read, and a claim that is no such curve.
        self.assertIsNone(linked.discover([]))
        self.assertIsNone(linked.discover([compose.tree({'aaa': 1, 'bb': -1, '': -17}, {'a': 0, 'b': 1})]))


class LastResort(unittest.TestCase):
    def record(self, poly):
        return dict(id='k', polynomials=[compose.tree(poly, {'a': 0, 'b': 1})], divides=[])

    def test_registry(self):
        self.assertEqual([m.name for m in registry.LAST], ['linked_identity'])
        self.assertNotIn(registry.BY_NAME['linked_identity'], registry.METHODS)
        method, seed = registry.last(self.record(LINKED), {}, None)
        self.assertIs(method, registry.BY_NAME['linked_identity'])
        self.assertEqual(seed['plan']['c'], [3, -3])
        self.assertEqual(registry.last(self.record(soluble(LINKED)), {}, None), (None, None))

    def test_small_point_first(self):
        # A curve with a small integer point has no proof, so it is not searched: the check
        # of the identity search comes first.
        with mock.patch.object(linked, 'search', side_effect=AssertionError('searched')):
            for poly in (*map(soluble, (LINKED, NEGATIVE, THREE, TWO, EXACT)), POINT):
                self.assertIsNone(linked.discover([compose.tree(poly, {'a': 0, 'b': 1})]))
        # A curve without one is searched.
        with mock.patch.object(linked, 'search', return_value=None) as searched:
            self.assertIsNone(linked.discover([compose.tree(LINKED, {'a': 0, 'b': 1})]))
        searched.assert_called_once()

    def test_modules(self):
        # LinkedIdentity imports the other two, so they are compiled first.
        modules, _, methods = theorems._steps_modules([dict(method='linked_identity', plan={})])
        self.assertEqual(modules[-3:], ['QuadraticIdentity', 'HilbertSymbol', 'LinkedIdentity'])
        self.assertEqual(methods, {'linked_identity'})
        source = (theorems.ROOT / 'lean' / 'LinkedIdentity.lean').read_text()
        self.assertEqual(source.splitlines()[:2], ['import HilbertSymbol', 'import QuadraticIdentity'])

    def test_claims_import(self):
        # Steps.lean of a linked pair imports AdynatosResidues through QuadraticIdentity, so
        # Claims.lean does not inline that module for another claim of the batch.
        rows = {
            'mod': dict(status='PROVED', theorem='AdynatosClaim_mod', statement='∀ x : ℤ, x^2 = 3 → False',
                        term='Adynatos.Residues.reject ...'),
            'step': dict(status='PROVED', theorem='AdynatosClaim_step', statement='True', term='AdynatosStep0',
                         seed=dict(method='linked_identity', name='AdynatosStep0', plan={})),
        }
        text = theorems.claims_text(rows)
        self.assertIn('import Steps\n', text)
        self.assertNotIn('namespace Adynatos.Residues', text)

    def propose(self, first=None, chain=None, pulled=None, context=None, last=None):
        """What `propose` asks, in order, when each stage answers as given."""
        asked = []
        fake = types.SimpleNamespace(module=types.SimpleNamespace(emit=lambda *a: ('False', 'trivial')))

        def stage(name, seed, paired):
            def ask(*args):
                asked.append(name)
                return ((fake, seed) if seed else (None, None)) if paired else seed
            return ask
        step = dict(method='jump', poly={}, variables='ab', plan={})
        seeds = {name: dict(step) if given else None for name, given in
                 (('first', first), ('chain', chain), ('pulled', pulled), ('context', context), ('last', last))}
        if chain:
            seeds['chain'] = dict(method='compose', poly={}, variables='ab',
                                  plan=dict(seed=dict(step), steps=[]))
        lines = 'POLYNOMIALS ' + json.dumps(self.record(LINKED))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.multiple(
                registry, first=stage('first', seeds['first'], True), last=stage('last', seeds['last'], True),
                BY_NAME={'jump': fake}), mock.patch.multiple(
                compose, discover=stage('chain', seeds['chain'], False),
                pulled=stage('pulled', seeds['pulled'], False),
                discover_context=stage('context', seeds['context'], False), emit=fake.module.emit):
            found = theorems.propose({'k': 'claim'}, Path(tmp), lambda mod: lines if mod == 'Equations' else '',
                                     'import Probe\n')
        return asked, bool(found)

    def test_asked_last(self):
        # The methods of last resort are asked only when no method, no chain of reductions, no
        # scaled image and no split of the context has a step, so they change no proof the
        # engine has.
        stages = ['first', 'chain', 'pulled', 'context', 'last']
        self.assertEqual(self.propose(first=True), (stages[:1], True))
        self.assertEqual(self.propose(chain=True), (stages[:2], True))
        self.assertEqual(self.propose(pulled=True), (stages[:3], True))
        self.assertEqual(self.propose(context=True), (stages[:4], True))
        self.assertEqual(self.propose(last=True), (stages, True))
        self.assertEqual(self.propose(), (stages, False))

    def test_proposed(self):
        # The engine's own stages on the curve, with the identity search cut short: the step
        # is the linked pair, and Steps.lean imports its three modules.
        asked = []
        lines = 'POLYNOMIALS ' + json.dumps(self.record(LINKED))

        def compiled(mod):
            asked.append(mod)
            return lines if mod == 'Equations' else ''
        off = mock.patch.object(identity, 'search', lambda F, budget=None: None)
        with tempfile.TemporaryDirectory() as tmp, off:
            seeds = theorems.propose({'k': 'claim'}, Path(tmp), compiled, 'import Probe\n')
            steps = (Path(tmp) / 'Steps.lean').read_text()
        self.assertEqual(seeds['k']['method'], 'linked_identity')
        self.assertEqual(asked[-4:], ['QuadraticIdentity', 'HilbertSymbol', 'LinkedIdentity', 'Steps'])
        self.assertIn('import LinkedIdentity\n', steps)
        self.assertIn('Adynatos.LinkedIdentity.pair [3, 7, 37] 5', steps)


@unittest.skipUnless(all(shutil.which(x, path=tool_env()['PATH']) for x in TOOLS), 'requires both proof checkers')
class LinkedProofs(unittest.TestCase):
    def setUp(self):
        self.addCleanup(setattr, identity, 'BUDGET', identity.BUDGET)
        identity.BUDGET = 2000

    def test_pair_from_the_equation(self):
        # No identity settles the curve, on either side of the mirror, so the engine comes to
        # the linked pair. Lean reads the symbol -1 at 3 from the residues modulo 9.
        cases = {
            'linked': '∀ x y : ℤ, x^4+x*y+y^3+y^2-3 = 0 → False',
            # Witness (0, 0).
            'control': '∀ x y : ℤ, x^4+x*y+y^3+y^2 = 0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        self.assertEqual(report['results']['linked']['status'], 'PROVED')
        seed = report['results']['linked']['seed']
        self.assertEqual(seed['method'], 'linked_identity')
        self.assertEqual(seed['plan']['local'], [[2, 3, 1], [3, 2, -1], [7, 1, 1], [37, 1, 1]])
        self.assertNotEqual(report['results']['control']['status'], 'PROVED')

    def test_each_place(self):
        # The symbol -1 at infinity with no odd prime, at 3 and at 2, with the identity search
        # switched off so that each claim comes to the pair. The signs need G and the norm at
        # one x, and a fibre with no point modulo 2, 3 or 5. The last claim names the cubic
        # variable first, so its step has y = a and x = b.
        self.addCleanup(setattr, identity, 'search', identity.search)
        identity.search = lambda F, budget=None: None
        cases = {
            'negative': '∀ x y : ℤ, x^4+x^2+x+y^3+y^2-x*y+1 = 0 → False',
            'three': '∀ x y : ℤ, x^4+x^2+y^3-y^2+x*y+3 = 0 → False',
            'two': '∀ x y : ℤ, x^4+2*x+y^3-y^2+x*y-2*y+5 = 0 → False',
            'exact': '∀ x y : ℤ, y^3-2*y = 3-x^4 → False',
            # Witness (0, 0) for each.
            'negative_control': '∀ x y : ℤ, x^4+x^2+x+y^3+y^2-x*y = 0 → False',
            'three_control': '∀ x y : ℤ, x^4+x^2+y^3-y^2+x*y = 0 → False',
            'two_control': '∀ x y : ℤ, x^4+2*x+y^3-y^2+x*y-2*y = 0 → False',
            'exact_control': '∀ x y : ℤ, y^3-2*y = -x^4 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        results = report['results']
        for key, inf, local in (('negative', -1, [[2, 5, 1]]), ('three', 1, [[2, 3, 1], [3, 2, -1]]),
                                ('two', 1, [[2, 5, -1], [5, 1, 1], [7, 1, 1]]),
                                ('exact', 1, [[2, 4, -1], [13, 1, 1], [23, 1, 1]])):
            self.assertEqual(results[key]['status'], 'PROVED')
            self.assertEqual(results[key]['seed']['method'], 'linked_identity')
            plan = results[key]['seed']['plan']
            self.assertEqual((plan['inf'], plan['local']), (inf, local))
            self.assertNotEqual(results[key + '_control']['status'], 'PROVED')
        self.assertEqual(results['negative']['seed']['plan']['primes'], [])
        plan = results['exact']['seed']['plan']
        self.assertEqual((plan['x'], plan['y']), ('b', 'a'))

    def test_false_symbols_fail_in_lean(self):
        # A plan that moves the -1 from 3 to 7 still multiplies to -1, and Lean reads the
        # residues itself: `decide` proves that the scan at 3 is false, so nothing is proved.
        # The engine keeps the end of Lean's output, which is the end of that proposition.
        real = linked.search

        def moved(F):
            plan = real(F)
            if plan:
                plan['local'] = [[p, e, -eps if p in (3, 7) else eps] for p, e, eps in plan['local']]
            return plan
        self.addCleanup(setattr, linked, 'search', real)
        linked.search = moved
        cases = {'linked': '∀ x y : ℤ, x^4+x*y+y^3+y^2-3 = 0 → False'}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'proofs'
            with self.assertRaisesRegex(RuntimeError, r'(?s)lean failed.*=\s+true\s+is false'):
                search(cases, 3, out)
            self.assertFalse(out.exists())


if __name__ == '__main__':
    unittest.main()
