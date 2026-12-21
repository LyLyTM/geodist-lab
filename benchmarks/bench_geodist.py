"""Benchmark / exploration tables for geodist-lab (15 tables).

Exact tables use integer/Fraction arithmetic only; the last two are
float defect explorations and are labelled as such.
Run: python3 benchmarks/bench_geodist.py
"""

import sys
import time
from fractions import Fraction
from math import gcd as igcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from geodist_lab.core import *  # noqa: E402,F401,F403


def table(i, title):
    print("\n== Bang %d: %s ==" % (i, title))


def main():
    t0 = time.time()

    table(1, "Phan loai Theorem A theo cap so mu dau vao n<=N")
    for nmax in (10, 20, 30, 40, 60, 100):
        c = theorem_A_counts(nmax)
        print("N=%3d cap=%5d  N=3:%5d N=4:%3d N=5:%3d  co phan biet=%5d"
              % (nmax, c["pairs"], c["N3"], c["N4"], c["N5"],
                 c["distinct_bases"]))

    table(2, "Chung nhan T(x) chinh xac (khoang huu ti + gcd + dau g(1)), n<=20")
    counts, bad, maxM, maxK = {}, 0, 0, 0
    for n in range(1, 21):
        for m in range(0, n):
            T, (M, K) = certify_T(n, m)
            maxM, maxK = max(maxM, M), max(maxK, K)
            _, N = classify_from_T(T)
            counts[N] = counts.get(N, 0) + 1
    print("so cap theo N:", counts, " M toi da:", maxM, " K toi da:", maxK)

    table(3, "Census gcd hai tam thuc X^n-X^m-1 (1<=m<n<=N)")
    for nmax in (20, 30, 40):
        c = gcd_census(nmax)
        print("N=%d tam thuc=%d cap=%d gcd khong hang=%d (%.2f%%) "
              "nghiem chung >1: %d cap %s hist bac gcd=%s"
              % (nmax, c["trinomials"], c["pairs"], c["nonconstant"],
                 100.0 * c["nonconstant"] / c["pairs"],
                 len(c["shared_gt1"]), c["shared_gt1"],
                 dict(sorted(c["degree_hist"].items()))))

    table(4, "Phi_6 | P_{a,b} (nguyen to cung nhau) theo modulo 6")
    for ra in range(6):
        row = []
        for rb in range(6):
            vals = [phi6_divides(a, b) for a in range(2, 61)
                    for b in range(1, a)
                    if igcd(a, b) == 1 and a % 6 == ra and b % 6 == rb]
            row.append("all" if vals and all(vals) else
                       "none" if vals and not any(vals) else "-")
        print("a mod 6 =", ra, row)

    table(5, "He so giua cua f * reciprocal(f) va bac (eq. 3)")
    for n, m in [(5, 4), (7, 3), (6, 3), (10, 1), (12, 11)]:
        f = trinomial(n, m)
        prod = pmul(f, preciprocal(f))
        print("(n,m)=(%d,%d) he so X^n = %s, so he so khac 0: %d"
              % (n, m, prod[n], sum(1 for c in prod if c)))

    table(6, "Tu buoc cuc tri theo loai quan he T(x)")
    cases = [("rong", {}), ("x^n=2 (n=3)", {0: 3}),
             ("don (5,2)", {2: 5}), ("don (7,3)", {3: 7}),
             ("vang d=1", {1: 2}), ("vang d=3", {3: 6}),
             ("plastic d=1", {1: 3, 4: 5}),
             ("plastic d=2", {2: 6, 8: 10}),
             ("plastic d=5", {5: 15, 20: 25})]
    for name, T in cases:
        size, words = extremal_words(T)
        print("%-14s N=%d tu cuc tri=%s" % (name, size, words))

    table(7, "Bon diem: 16 mau plastic, 5 dung (Muc 7); vang 4 mau 1 dung")
    T = {1: 3, 4: 5}
    print("plastic 4 diem:", sorted(admissible_words(T, 4)),
          " 5 diem:", sorted(admissible_words(T, 5)),
          " 6 diem:", admissible_words(T, 6))
    print("vang 4 diem:", admissible_words({1: 2}, 4),
          " 5 diem:", admissible_words({1: 2}, 5))

    table(8, "Bon mau Prop 5.2 cho quan he don (n,m)")
    for n, m in [(2, 1), (3, 1), (5, 2), (5, 4), (7, 3), (6, 2)]:
        print("(n,m)=(%d,%d):" % (n, m),
              [(r[0], "m3=%d" % r[2], r[3]) for r in four_point_patterns(n, m)])

    table(9, "Khoang cach tap cuc tri E_phi, E_rho (so mu chinh xac)")
    zero2, zero3 = (Fraction(0),) * 2, (Fraction(0),) * 3
    Ephi = [zero2, phi_pow(0), phi_pow(1), phi_pow(2)]
    print("E_phi so mu:", sorted(distance_exponents_phi(Ephi).values()))
    Erho = [zero3, rho_pow(0), rho_pow(1), rho_pow(2), rho_pow(3)]
    print("E_rho so mu:", sorted(distance_exponents_rho(Erho).values()))
    Erho2 = [zero3, rho_pow(0), rho_pow(2), rho_pow(3), rho_pow(5)]
    print("E'_rho so mu:", sorted(distance_exponents_rho(Erho2).values()))

    table(10, "Triad tai 1 va tinh khong suy bien luoi logarit (Muc 10)")
    for name, T in [("plastic", [(3, 1), (5, 4)]), ("vang", [(2, 1)]),
                    ("lambda=2", [(1, 0)]), ("don (5,2)", [(5, 2)]),
                    ("vang d=2", [(4, 2)]), ("plastic d=2", [(6, 2), (10, 8)]),
                    ("rong", [])]:
        g, sizes = lattice_components(T)
        print("%-12s triad co thu tu=%2d g=%d thanh phan noi=%s"
              % (name, len(triads_at_unity(T)), g,
                 sizes if len(sizes) <= 4 else "%d thanh phan" % len(sizes)))

    table(11, "Campolina-Mailybaev: cap nguyen to cung nhau a<b<=62, lambda>=1.05")
    total, ge, ex = cm_counts(62)
    print("tong=%d lambda>=1.05: %d (%.1f%%); (1,3) va (4,5) trong danh sach: %s %s"
          % (total, ge, 100.0 * ge / total, (1, 3) in ex, (4, 5) in ex))
    for bound in (10, 20, 40, 62, 100):
        t, g2, _ = cm_counts(bound)
        print("  b<=%3d: tong=%5d lambda>=1.05:%5d (%.1f%%)"
              % (bound, t, g2, 100.0 * g2 / t))

    table(12, "Nguong 1.05: d nho nhat de rho^(1/d), phi^(1/d), 2^(1/d) < 1.05")
    print(below_105_thresholds())

    table(13, "Co huu ti: T(x) day du cho x=p/q")
    for p, q in [(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 5), (11, 10)]:
        T, (M, K) = rational_base_relations(p, q)
        print("x=%d/%d T=%s (M,K)=(%d,%d) N=%d"
              % (p, q, T, M, K, classify_from_T(T)[1]))

    table(14, "Bay dung sai: x=2+10^-k, x-1 so voi 1 (chinh xac)")
    for k in (5, 10, 15, 16, 20, 30):
        x = Fraction(2) + Fraction(1, 10 ** k)
        print("k=%2d x-1-1 = 10^-%d, float(x)==2.0: %s"
              % (k, k, float(x) == 2.0))

    table(15, "Kham pha so (float): defect 4/5/6 diem theo co x")
    import math
    bases = [("phi", (1 + math.sqrt(5)) / 2), ("rho", 1.324717957244746),
             ("sqrt2", math.sqrt(2)), ("x(5,2)", None), ("x(3,1)=rho", None),
             ("3/2", 1.5), ("2", 2.0)]
    # root of X^5-X^2-1 by float bisection for the numeric table
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if mid ** 5 - mid ** 2 - 1 < 0:
            lo = mid
        else:
            hi = mid
    bases[3] = ("x(5,2)~%.4f" % lo, lo)
    bases[4] = ("phi^(1/2)", math.sqrt((1 + math.sqrt(5)) / 2))
    for name, x in bases:
        row = []
        for size in (4, 5, 6):
            d, gaps = best_defect_numeric(x, size)
            row.append("%d diem: defect=%.4f gaps=%s" % (size, d, gaps))
        print("%-14s %s" % (name, " | ".join(row)))

    print("\nTong thoi gian: %.1f giay" % (time.time() - t0))


if __name__ == "__main__":
    main()
