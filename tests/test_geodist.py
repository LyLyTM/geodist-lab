import unittest
from fractions import Fraction
from math import gcd as igcd

from geodist_lab.core import *


class TestPolynomials(unittest.TestCase):
    def test_factorisation_plastic(self):
        # X^5 - X^4 - 1 = Phi_6 (X^3 - X - 1)
        self.assertEqual(pmul(PHI6, trinomial(3, 1)), trinomial(5, 4))

    def test_reciprocal_middle_coefficient(self):
        # eq. (3): coefficient of X^n in f * reciprocal(f) is 3
        for n in range(2, 15):
            for m in range(1, n):
                f = trinomial(n, m)
                prod = pmul(f, preciprocal(f))
                self.assertEqual(prod[n], 3)
                self.assertEqual(pdeg(prod), 2 * n)

    def test_phi6_criterion(self):
        for a in range(2, 41):
            for b in range(1, a):
                if igcd(a, b) == 1:
                    self.assertEqual(
                        phi6_divides(a, b),
                        (a % 6, b % 6) in [(1, 2), (5, 4)],
                        (a, b))

    def test_remark_36_sign(self):
        # X^50 - X^4 - 1 divisible by X^4 - X^2 + 1, not X^4 + X^2 + 1
        self.assertEqual(pmod(trinomial(50, 4),
                              [1, 0, -1, 0, 1]), [])
        self.assertNotEqual(pmod(trinomial(50, 4),
                                 [1, 0, 1, 0, 1]), [])

    def test_step5_unique(self):
        self.assertEqual(step5_solutions(300), [(3, 1, 4)])

    def test_common_root_only_plastic_small(self):
        c = gcd_census(15)
        self.assertEqual(c["shared_gt1"],
                         [((3, 1), (5, 4)), ((6, 2), (10, 8)),
                          ((9, 3), (15, 12))])

    def test_m0_never_shares(self):
        for n in range(1, 13):
            for b in range(2, 13):
                for a in range(1, b):
                    g = pgcd(trinomial(n, 0), trinomial(b, a))
                    self.assertLess(pdeg(g), 1)


class TestCertifyT(unittest.TestCase):
    def expected_T(self, n, m):
        if m >= 1 and n == 2 * m:
            return ((n, m),)
        if m >= 1 and n == 3 * m:
            return ((3 * m, m), (5 * m, 4 * m))
        if m >= 4 and m % 4 == 0 and n == 5 * (m // 4):
            d = m // 4
            return ((3 * d, d), (5 * d, 4 * d))
        return ((n, m),)

    def test_certify_up_to_12(self):
        for n in range(1, 13):
            for m in range(0, n):
                T, _ = certify_T(n, m)
                self.assertEqual(T, self.expected_T(n, m), (n, m))

    def test_classify(self):
        self.assertEqual(classify_from_T(()), ("empty", 2))
        self.assertEqual(classify_from_T(((3, 1), (5, 4)))[1], 5)
        self.assertEqual(classify_from_T(((6, 3),))[1], 4)
        self.assertEqual(classify_from_T(((4, 0),))[1], 3)
        self.assertEqual(classify_from_T(((5, 2),))[1], 3)

    def test_theorem_A_counts_60(self):
        c = theorem_A_counts(60)
        self.assertEqual((c["pairs"], c["N3"], c["N4"], c["N5"],
                          c["distinct_bases"]),
                         (1830, 1768, 30, 32, 1818))

    def test_rational_bases(self):
        self.assertEqual(rational_base_relations(2, 1)[0], ((1, 0),))
        for p, q in [(3, 2), (4, 3), (5, 4), (7, 5), (9, 8)]:
            self.assertEqual(rational_base_relations(p, q)[0], ())

    def test_enclosure_signs(self):
        for n, m in [(3, 1), (2, 1), (7, 5), (10, 0)]:
            lo, hi = root_enclosure(n, m, bits=50)
            self.assertLess(peval(trinomial(n, m), lo), 0)
            self.assertGreaterEqual(peval(trinomial(n, m), hi), 0)
            self.assertLessEqual(hi - lo, Fraction(1, 2 ** 50))


class TestWords(unittest.TestCase):
    def test_plastic_words(self):
        T = {1: 3, 4: 5}
        self.assertEqual(sorted(admissible_words(T, 4)),
                         [(-4, 1), (-4, 4), (-1, -1), (-1, 4), (1, 1)])
        size, words = extremal_words(T)
        self.assertEqual(size, 5)
        self.assertEqual(sorted(words), [(-4, 1, 1), (-1, -1, 4)])
        self.assertEqual(admissible_words(T, 6), [])

    def test_golden_words(self):
        T = {1: 2}
        size, words = extremal_words(T)
        self.assertEqual((size, words), (4, [(-1, 1)]))
        self.assertEqual(admissible_words(T, 5), [])

    def test_single_relation_max3(self):
        for n in range(2, 21):
            for m in range(0, n):
                if m >= 1 and n == 2 * m:
                    continue
                if m >= 1 and n == 3 * m:
                    continue  # plastic: second relation exists
                T = {m: n}
                self.assertEqual(max_size_from_T(T), 3, (n, m))

    def test_four_point_patterns(self):
        # generic (5,2): no pattern admissible; golden (2,1): only P3
        self.assertFalse(any(r[3] for r in four_point_patterns(5, 2)))
        rows = four_point_patterns(2, 1)
        self.assertEqual([r[0] for r in rows if r[3]], [(-1, 1)])
        # P1 with n = 3m would be plastic, excluded for single relation
        rows = four_point_patterns(6, 2)
        self.assertTrue(rows[0][3])  # combinatorially, before Lemma C

    def test_reflection_words(self):
        # reflection: (d1..dk) -> (-dk..-d1); plastic extremal pair
        self.assertEqual(tuple(-d for d in reversed((-4, 1, 1))),
                         (-1, -1, 4))
        # golden word is self-reflective
        self.assertEqual(tuple(-d for d in reversed((-1, 1))), (-1, 1))


class TestExtremalSets(unittest.TestCase):
    def test_E_phi(self):
        pts = [phi_pow(0), phi_pow(0), phi_pow(1), phi_pow(2)]
        pts[0] = (Fraction(0), Fraction(0))
        pts[1] = (Fraction(1), Fraction(0))
        d = distance_exponents_phi(pts)
        self.assertIsNotNone(d)
        self.assertEqual(sorted(d.values()), [-1, 0, 0, 1, 1, 2])

    def test_E_rho(self):
        zero = (Fraction(0),) * 3
        pts = [zero, rho_pow(0), rho_pow(1), rho_pow(2), rho_pow(3)]
        d = distance_exponents_rho(pts)
        self.assertIsNotNone(d)
        self.assertEqual(sorted(d.values()),
                         [-4, -3, -2, -1, 0, 0, 1, 1, 2, 3])

    def test_E_rho_reflection(self):
        # rho^5 - rho^2 E_rho = E'_rho = {0, 1, rho^2, rho^3, rho^5}
        zero = (Fraction(0),) * 3
        E = [zero, rho_pow(0), rho_pow(1), rho_pow(2), rho_pow(3)]
        r5, r2 = rho_pow(5), rho_pow(2)
        refl = []
        for p in E:
            prod = _rho_mul_test(r2, p)
            refl.append(tuple(a - b for a, b in zip(r5, prod)))
        self.assertEqual(sorted(refl),
                         sorted([zero, rho_pow(0), rho_pow(2),
                                 rho_pow(3), rho_pow(5)]))
        d = distance_exponents_rho(sorted(
            [zero, rho_pow(0), rho_pow(2), rho_pow(3), rho_pow(5)],
            key=lambda t: float(t[0]) + 1.3247 * float(t[1])
            + 1.3247 ** 2 * float(t[2])))
        self.assertIsNotNone(d)

    def test_units(self):
        # phi^{-1} = phi - 1; rho^{-1} = rho^2 - 1
        self.assertEqual(phi_pow(-1), (Fraction(-1), Fraction(1)))
        self.assertEqual(rho_pow(-1),
                         (Fraction(-1), Fraction(0), Fraction(1)))
        self.assertEqual(phi_pow(7), (Fraction(8), Fraction(13)))


def _rho_mul_test(a, b):
    # local copy via rho_pow algebra: use core private through import
    from geodist_lab import core
    return core._rho_mul(a, b)


class TestLattices(unittest.TestCase):
    def test_triad_counts(self):
        self.assertEqual(len(triads_at_unity([(3, 1), (5, 4)])), 12)
        self.assertEqual(len(triads_at_unity([(2, 1)])), 6)
        self.assertEqual(len(triads_at_unity([(1, 0)])), 3)
        self.assertEqual(len(triads_at_unity([(5, 2)])), 6)

    def test_nondegenerate_iff_g1(self):
        for T, g in [([(3, 1), (5, 4)], 1), ([(2, 1)], 1),
                     ([(1, 0)], 1), ([(4, 2)], 2), ([(6, 2), (10, 8)], 2),
                     ([(5, 2)], 1)]:
            gg, sizes = lattice_components(T)
            self.assertEqual(gg, g)
            if g == 1:
                self.assertEqual(len(sizes), 1)
            else:
                self.assertGreater(len(sizes), 1)

    def test_cm_counts(self):
        total, ge, ex = cm_counts(62)
        self.assertEqual((total, ge), (1191, 199))
        self.assertIn((1, 3), ex)
        self.assertIn((4, 5), ex)

    def test_thresholds_105(self):
        self.assertEqual(below_105_thresholds(),
                         {"rho": 6, "phi": 10, "two": 15})


    def test_residue_field_bounds(self):
        # Remark 9.5: X^2+X+1 irreducible over F_2 (no root) => |S|<=4
        # in Z[phi]; (5, rho-2) has norm 5 since 2^3-2-1 = 5 == 0 mod 5
        self.assertTrue(all((t * t + t + 1) % 2 == 1 for t in (0, 1)))
        self.assertEqual((2 ** 3 - 2 - 1) % 5, 0)


class TestNumericDefect(unittest.TestCase):
    def test_defect_zero_at_extremal(self):
        phi = (1 + 5 ** 0.5) / 2
        d, gaps = best_defect_numeric(phi, 4)
        self.assertLess(d, 1e-9)
        rho = 1.324717957244746
        d, gaps = best_defect_numeric(rho, 5)
        self.assertLess(d, 1e-9)
        d6, _ = best_defect_numeric(rho, 6)
        self.assertGreater(d6, 0.01)

    def test_defect_positive_generic(self):
        # x = sqrt(2): N=3, four points must have positive defect
        d, _ = best_defect_numeric(2 ** 0.5, 4)
        self.assertGreater(d, 0.01)


if __name__ == "__main__":
    unittest.main()
