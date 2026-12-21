"""Exact laboratory for finite real sets whose distances lie in one
geometric progression (rank-one Lenstra constant), arXiv:2612.30182.

Everything in the exact core uses integer / Fraction arithmetic:
polynomial gcd and Sturm counts over Q, rational root enclosures,
step-word combinatorics from the relation set T(x), and arithmetic in
Q(phi) and Q(rho).  Floats appear only in clearly-labelled numeric
exploration helpers (defect of near-miss point sets).
"""

from fractions import Fraction
from itertools import product
from math import gcd as igcd

__all__ = [
    "trim", "pdeg", "padd", "psub", "pmul", "pscale", "pdivmod", "pmod",
    "pgcd", "peval", "pderiv", "preciprocal", "trinomial", "PHI6",
    "sturm_count_gt", "common_root_gt1", "gcd_census",
    "root_enclosure", "certify_T", "classify_from_T", "theorem_A_counts",
    "tau", "word_admissible", "admissible_words", "max_size_from_T",
    "extremal_words", "four_point_patterns",
    "phi_pow", "rho_pow", "distance_exponents_phi", "distance_exponents_rho",
    "triads_at_unity", "lattice_components", "cm_counts",
    "step5_solutions", "phi6_divides", "below_105_thresholds",
    "rational_base_relations", "defect_numeric", "best_defect_numeric",
]

# ----------------------------------------------------------------------
# Polynomials over Q, coefficient list low -> high, Fraction entries.
# ----------------------------------------------------------------------

def trim(p):
    p = [Fraction(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def pdeg(p):
    return len(trim(p)) - 1


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(n)])


def psub(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                 for i in range(n)])


def pmul(a, b):
    if not trim(a) or not trim(b):
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] += ca * cb
    return trim(out)


def pscale(a, s):
    return trim([c * s for c in a])


def pdivmod(a, b):
    a, b = trim(a), trim(b)
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    r = a[:]
    while r and len(r) >= len(b):
        k = len(r) - len(b)
        c = r[-1] / b[-1]
        q[k] = c
        for j in range(len(b)):
            r[k + j] -= c * b[j]
        r = trim(r)
    return trim(q), r


def pmod(a, b):
    return pdivmod(a, b)[1]


def _int_poly(p):
    """Primitive integer multiple of a rational polynomial."""
    from math import gcd as _g
    p = trim(p)
    if not p:
        return []
    den = 1
    for c in p:
        den = den * c.denominator // _g(den, c.denominator)
    ints = [int(c * den) for c in p]
    content = 0
    for v in ints:
        content = _g(content, v)
    if content > 1:
        ints = [v // content for v in ints]
    if ints[-1] < 0:
        ints = [-v for v in ints]
    return ints


def _mod_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def _mod_gcd(a, b, prime):
    """Monic gcd over F_prime of integer polynomials a, b."""
    a = _mod_trim([v % prime for v in a])
    b = _mod_trim([v % prime for v in b])
    while b:
        # a mod b over F_prime
        r = a[:]
        inv_lead = pow(b[-1], -1, prime)
        while r and len(r) >= len(b):
            k = len(r) - len(b)
            c = r[-1] * inv_lead % prime
            for j in range(len(b)):
                r[k + j] = (r[k + j] - c * b[j]) % prime
            _mod_trim(r)
        a, b = b, r
    if not a:
        return []
    inv = pow(a[-1], -1, prime)
    return [v * inv % prime for v in a]


_PRIMES = [2147483647, 1000000007, 1000000009, 998244353, 1004535809]


def pgcd(a, b):
    """Monic gcd over Q, computed modulo several primes and lifted
    by CRT.  Exactness is certified, not probabilistic: the lifted
    candidate is checked to divide both inputs over Q, and its
    degree equals the gcd degree modulo a prime, which bounds the
    degree of the true monic gcd (its reduction mod p, of the same
    degree, divides both reductions).  Falls back to Fraction
    Euclid if the prime list is ever exhausted."""
    ai, bi = _int_poly(a), _int_poly(b)
    if not ai:
        return [Fraction(v, bi[-1]) for v in bi] if bi else []
    if not bi:
        return [Fraction(v, ai[-1]) for v in ai]
    if len(ai) == 1 or len(bi) == 1:
        return [Fraction(1)]
    results = []  # (prime, monic gcd mod prime)
    for prime in _PRIMES:
        results.append((prime, _mod_gcd(ai, bi, prime)))
        degs = [len(g) - 1 for _, g in results]
        d = min(degs)
        if d == 0:
            return [Fraction(1)]
        chosen = [(p, g) for (p, g), dg in zip(results, degs) if dg == d]
        modulus = 1
        for p, _ in chosen:
            modulus *= p
        # coefficient bound for a monic factor of a trinomial is
        # < 2^(d+1); require modulus comfortably above twice that,
        # otherwise keep adding primes.  Division check below is
        # the real certificate either way.
        if modulus <= 2 ** (d + 3) and len(results) < len(_PRIMES):
            continue
        coeffs = []
        for i in range(d + 1):
            # CRT over chosen primes, symmetric representative
            x, M = 0, 1
            for p, g in chosen:
                r = g[i] if i < len(g) else 0
                t = ((r - x) * pow(M, -1, p)) % p
                x += M * t
                M *= p
            if x > M // 2:
                x -= M
            coeffs.append(Fraction(x))
        cand = trim(coeffs)
        if pdeg(cand) == d and not pmod(a, cand) and not pmod(b, cand):
            return cand
    # Fallback: plain Fraction Euclid (slow, always correct).
    x, y = trim(a), trim(b)
    while y:
        x, y = y, pmod(x, y)
    return pscale(x, Fraction(1, 1) / x[-1])


def _gf2_mask(p):
    mask = 0
    for i, c in enumerate(trim(p)):
        if c.denominator % 2 == 1 and c.numerator % 2 == 1:
            mask |= 1 << i
    return mask


def _gf2_gcd_deg(a, b):
    """Degree of gcd over F_2 of bitmask polynomials.  Screening:
    a common monic factor over Z reduces mod 2 to a common factor
    of the same degree, so degree 0 here implies coprime over Q."""
    while b:
        # a mod b over F_2
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a.bit_length() - 1 if a else -1


def peval(p, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(trim(p)):
        acc = acc * x + c
    return acc


def pderiv(p):
    p = trim(p)
    return trim([i * p[i] for i in range(1, len(p))])


def preciprocal(p):
    """X^deg P(1/X)."""
    p = trim(p)
    return trim(list(reversed(p)))


def trinomial(n, m):
    """P_{n,m} = X^n - X^m - 1  (m = 0 gives X^n - 2)."""
    if not (n > m >= 0):
        raise ValueError("need n > m >= 0")
    p = [Fraction(0)] * (n + 1)
    p[n] = Fraction(1)
    p[m] -= 1
    p[0] -= 1
    return trim(p)


PHI6 = [Fraction(1), Fraction(-1), Fraction(1)]  # X^2 - X + 1


def _sign_changes(vals):
    signs = []
    for v in vals:
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    return sum(1 for a, b in zip(signs, signs[1:]) if a != b)


def sturm_count_gt(p, bound=Fraction(1)):
    """Exact number of distinct real roots of p strictly above bound."""
    p = trim(p)
    if pdeg(p) < 1:
        return 0
    # squarefree part
    g = pgcd(p, pderiv(p))
    sq = pdivmod(p, g)[0] if pdeg(g) >= 1 else p
    seq = [sq, pderiv(sq)]
    while pdeg(seq[-1]) >= 1:
        r = pscale(pmod(seq[-2], seq[-1]), Fraction(-1))
        if not r:
            break
        seq.append(r)
    at_bound = _sign_changes([peval(s, bound) for s in seq])
    at_inf = _sign_changes([s[-1] for s in seq])
    return at_bound - at_inf


def common_root_gt1(n1, m1, n2, m2):
    """(gcd degree, number of common roots > 1) for two trinomials."""
    g = pgcd(trinomial(n1, m1), trinomial(n2, m2))
    if pdeg(g) < 1:
        return 0, 0
    # Unique simple root > 1 of a trinomial, value -1 at 1:
    # the gcd contains it iff g(1) < 0.
    return pdeg(g), 1 if peval(g, Fraction(1)) < 0 else 0


def gcd_census(nmax):
    """All pairs of distinct trinomials X^n-X^m-1, 1<=m<n<=nmax.

    Returns dict with counts: pairs, nonconstant gcds, pairs sharing a
    root > 1 (with the list), and gcd-degree histogram.
    """
    polys = [(n, m) for n in range(2, nmax + 1) for m in range(1, n)]
    cache = {nm: trinomial(*nm) for nm in polys}
    masks = {nm: _gf2_mask(cache[nm]) for nm in polys}
    pairs = nonconst = 0
    shared = []
    hist = {}
    for i in range(len(polys)):
        for j in range(i + 1, len(polys)):
            pairs += 1
            if _gf2_gcd_deg(masks[polys[i]], masks[polys[j]]) < 1:
                continue  # coprime over Q, certified mod 2
            g = pgcd(cache[polys[i]], cache[polys[j]])
            d = pdeg(g)
            if d >= 1:
                nonconst += 1
                hist[d] = hist.get(d, 0) + 1
                if peval(g, Fraction(1)) < 0:
                    shared.append((polys[i], polys[j]))
    return {"pairs": pairs, "nonconstant": nonconst, "shared_gt1": shared,
            "degree_hist": hist, "trinomials": len(polys)}


# ----------------------------------------------------------------------
# Certifying T(x) and N(x) for the root x > 1 of an input trinomial,
# following the completeness argument of Section 11 (E3) of the paper:
# rational enclosure of x, bounds x^M (x-1) > 1 and x^K > 2 confine
# every relation x^m (x^k - 1) = 1 to m < M, k < K, and each candidate
# is decided exactly by gcd + Sturm.
# ----------------------------------------------------------------------

def root_enclosure(n, m, bits=80):
    """Rational interval (lo, hi), width <= 2^-bits, containing the
    unique root > 1 of P_{n,m}; exact endpoint signs."""
    p = trinomial(n, m)
    lo, hi = Fraction(1), Fraction(2)
    while peval(p, hi) < 0:
        hi *= 2
    for _ in range(bits + 4):
        mid = (lo + hi) / 2
        if peval(p, mid) < 0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= Fraction(1, 2 ** bits):
            break
    return lo, hi


def _relation_bounds(lo):
    """Smallest M with lo^M (lo-1) > 1 and smallest K with lo^K > 2,
    using only the certified lower bound lo < x."""
    M = 0
    pw = Fraction(1)
    while pw * (lo - 1) <= 1:
        pw *= lo
        M += 1
    K = 0
    pw = Fraction(1)
    while pw <= 2:
        pw *= lo
        K += 1
    return M, K


def certify_T(n, m, bits=80):
    """Complete relation set T(x) for x the root > 1 of P_{n,m},
    decided exactly (no tolerance).  Returns (T as sorted tuple of
    (n', m') pairs, (M, K) bounds used)."""
    lo, hi = root_enclosure(n, m, bits)
    M, K = _relation_bounds(lo)
    base = trinomial(n, m)
    base_mask = _gf2_mask(base)
    # Enclosures of x^e exclude almost every candidate exactly
    # (Section 11 completeness argument); survivors are decided by
    # gcd + sign, never by closeness.  Powers are computed in
    # Decimal with directed rounding (floor for lo^e, ceiling for
    # hi^e), so every exclusion is rigorous.
    from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
    ctx_lo = Context(prec=60, rounding=ROUND_FLOOR)
    ctx_hi = Context(prec=60, rounding=ROUND_CEILING)
    lo_dec = ctx_lo.divide(Decimal(lo.numerator), Decimal(lo.denominator))
    hi_dec = ctx_hi.divide(Decimal(hi.numerator), Decimal(hi.denominator))
    max_e = M + K
    lo_pow = [Decimal(1)]
    hi_pow = [Decimal(1)]
    for _ in range(max_e):
        lo_pow.append(ctx_lo.multiply(lo_pow[-1], lo_dec))
        hi_pow.append(ctx_hi.multiply(hi_pow[-1], hi_dec))
    T = []
    for mm in range(0, M):
        for k in range(1, K):
            nn = mm + k
            if hi_pow[nn] < 1 + lo_pow[mm] or lo_pow[nn] > 1 + hi_pow[mm]:
                continue
            cand = trinomial(nn, mm)
            if _gf2_gcd_deg(base_mask, _gf2_mask(cand)) < 1:
                continue
            g = pgcd(base, cand)
            # g | P_{n,m}, which has a unique simple root > 1 and
            # P(1) = -1; so g has that root iff g(1) < 0.
            if pdeg(g) >= 1 and peval(g, Fraction(1)) < 0:
                T.append((nn, mm))
    return tuple(sorted(T)), (M, K)


def classify_from_T(T):
    """Lemma 4.3 case + N(x) from a complete relation set T."""
    T = tuple(sorted(T))
    if not T:
        return ("empty", 2)
    if len(T) == 2:
        (n1, m1), (n2, m2) = T
        d = m1
        if (n1, m1, n2, m2) == (3 * d, d, 5 * d, 4 * d):
            return ("plastic d=%d" % d, 5)
        return ("two relations (unexpected)", None)
    (n, m), = T
    if m == 0:
        return ("x^%d=2" % n, 3)
    if n == 2 * m:
        return ("golden d=%d" % m, 4)
    return ("single (%d,%d)" % (n, m), 3)


def theorem_A_counts(nmax):
    """Counts over input pairs 0<=m<n<=nmax predicted by Theorem A:
    golden pairs (2d,d), plastic pairs (3d,d)/(5d,4d), rest N=3;
    distinct bases subtract the plastic duplicates with both pairs
    in range."""
    pairs = [(n, m) for n in range(1, nmax + 1) for m in range(0, n)]
    golden = [p for p in pairs if p[1] >= 1 and p[0] == 2 * p[1]]
    plastic = [p for p in pairs
               if (p[1] >= 1 and p[0] == 3 * p[1])
               or (p[1] % 4 == 0 and p[1] >= 4 and p[0] == 5 * (p[1] // 4))]
    dup = sum(1 for d in range(1, nmax + 1)
              if 3 * d <= nmax and 5 * d <= nmax)
    return {"pairs": len(pairs), "N3": len(pairs) - len(golden) - len(plastic),
            "N4": len(golden), "N5": len(plastic),
            "distinct_bases": len(pairs) - dup}


# ----------------------------------------------------------------------
# Step-word combinatorics (Sections 2, 4, 5, 7).  A set with gap
# exponents e_1..e_r has steps delta_i = e_{i+1} - e_i.  A window sum
# is folded with Lemma 4.1: x^a + x^b in Gamma iff |a-b| in D(x).
# ----------------------------------------------------------------------

def tau(T, delta):
    """tau(delta) with 1 + x^delta = x^tau(delta); T maps m -> n."""
    if delta >= 0:
        return T[delta]
    return delta + T[-delta]


def _window_exponent(gaps, T):
    """Exponent of the window sum, or None if it is not a power of x."""
    acc = gaps[0]
    for e in gaps[1:]:
        d = abs(acc - e)
        if d not in T:
            return None
        acc = min(acc, e) + T[d]
    return acc


def word_admissible(steps, T):
    """steps: tuple of deltas; T: dict m -> n (complete relation set).
    Gaps normalised to start at exponent 0."""
    gaps = [0]
    for d in steps:
        gaps.append(gaps[-1] + d)
    r = len(gaps)
    for i in range(r):
        for j in range(i + 1, r):
            if _window_exponent(gaps[i:j + 1], T) is None:
                return False
    return True


def admissible_words(T, size):
    """All admissible step words for sets of `size` points."""
    if size <= 2:
        return [()]
    alphabet = sorted({s for m in T for s in (m, -m)})
    return [w for w in product(alphabet, repeat=size - 2)
            if word_admissible(w, T)]


def max_size_from_T(T, cap=9):
    """Largest size with an admissible word (searching up to cap),
    purely from the relation set."""
    size = 2
    while size < cap and admissible_words(T, size + 1):
        size += 1
    return size


def extremal_words(T):
    size = max_size_from_T(T)
    return size, admissible_words(T, size)


def four_point_patterns(n, m):
    """Proposition 5.2 table: the four candidate step words for a
    single relation (n, m), m > 0, with m_3 and admissibility."""
    T = {m: n}
    rows = []
    for steps in [(m, m), (m, -m), (-m, m), (-m, -m)]:
        t = tau(T, -steps[0])
        m3 = abs(t - steps[1])
        rows.append((steps, t, m3, word_admissible(steps, T)))
    return rows


# ----------------------------------------------------------------------
# Exact arithmetic in Q(phi) and Q(rho); extremal sets and distances.
# phi: basis (1, phi), phi^2 = phi + 1.  rho: basis (1, rho, rho^2),
# rho^3 = rho + 1.  Elements are tuples of Fractions.
# ----------------------------------------------------------------------

def _phi_mul(a, b):
    # (a0 + a1 phi)(b0 + b1 phi), phi^2 = phi + 1
    return (a[0] * b[0] + a[1] * b[1],
            a[0] * b[1] + a[1] * b[0] + a[1] * b[1])


def phi_pow(e):
    if e >= 0:
        acc = (Fraction(1), Fraction(0))
        base = (Fraction(0), Fraction(1))
        while e:
            if e & 1:
                acc = _phi_mul(acc, base)
            base = _phi_mul(base, base)
            e >>= 1
        return acc
    # phi^{-1} = phi - 1
    acc = (Fraction(1), Fraction(0))
    base = (Fraction(-1), Fraction(1))
    e = -e
    while e:
        if e & 1:
            acc = _phi_mul(acc, base)
        base = _phi_mul(base, base)
        e >>= 1
    return acc


def _rho_mul(a, b):
    # basis 1, rho, rho^2 with rho^3 = rho + 1, rho^4 = rho^2 + rho
    c = [Fraction(0)] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    # reduce rho^4 = rho^2 + rho ; rho^3 = rho + 1
    c[2] += c[4]
    c[1] += c[4]
    c[1] += c[3]
    c[0] += c[3]
    return (c[0], c[1], c[2])


def rho_pow(e):
    if e >= 0:
        acc = (Fraction(1), Fraction(0), Fraction(0))
        base = (Fraction(0), Fraction(1), Fraction(0))
    else:
        # rho^{-1} = rho^2 - 1  (since rho^3 - rho = 1)
        acc = (Fraction(1), Fraction(0), Fraction(0))
        base = (Fraction(-1), Fraction(0), Fraction(1))
        e = -e
    while e:
        if e & 1:
            acc = _rho_mul(acc, base)
        base = _rho_mul(base, base)
        e >>= 1
    return acc


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def distance_exponents_phi(points):
    """points: list of Q(phi) elements sorted increasingly (checked
    numerically by caller); returns dict (i, j) -> exponent e with
    points[j] - points[i] = phi^e, or None if some distance is not a
    power of phi (search e in [-12, 12])."""
    table = {phi_pow(e): e for e in range(-12, 13)}
    out = {}
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            d = _sub(points[j], points[i])
            if d not in table:
                return None
            out[(i, j)] = table[d]
    return out


def distance_exponents_rho(points):
    table = {rho_pow(e): e for e in range(-12, 13)}
    out = {}
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            d = _sub(points[j], points[i])
            if d not in table:
                return None
            out[(i, j)] = table[d]
    return out


# ----------------------------------------------------------------------
# Logarithmic lattices / triads (Section 10).
# ----------------------------------------------------------------------

def triads_at_unity(T):
    """Ordered pairs (p, q) of signed exponents (sign, exp) with
    p + q = 1 in the lattice {+-lambda^Z}, from Lemma 10.2.
    Represented as ((sign_p, exp_p), (sign_q, exp_q))."""
    out = set()
    for (n, m) in T:
        # 1 = lambda^n - lambda^m
        out.add(((1, n), (-1, m)))
        out.add(((-1, m), (1, n)))
        # 1 = lambda^{n-m} - lambda^{-m}
        out.add(((1, n - m), (-1, -m)))
        out.add(((-1, -m), (1, n - m)))
        # 1 = lambda^{-n} + lambda^{m-n}
        out.add(((1, -n), (1, m - n)))
        out.add(((1, m - n), (1, -n)))
    return sorted(out)


def lattice_components(T, bound=30):
    """Components of the triad graph on {+-lambda^e : |e| <= bound}
    restricted to edges staying in the window; returns (g, sizes of
    components touching the interior |e| <= bound//2)."""
    g = 0
    for (n, m) in T:
        g = igcd(g, igcd(n, m))
    nodes = [(s, e) for s in (1, -1) for e in range(-bound, bound + 1)]
    parent = {v: v for v in nodes}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    # Lemma 10.3 generators: same-sign steps +-a, +-b for each (b, a)
    # in T, plus sign flip at fixed exponent (when T nonempty).
    for (s, e) in nodes:
        if T:
            union((s, e), (-s, e))
        for (n, m) in T:
            for step in (n, m):
                for e2 in (e + step, e - step):
                    if -bound <= e2 <= bound:
                        union((s, e), (s, e2))
    interior = [(s, e) for s in (1, -1)
                for e in range(-bound // 2, bound // 2 + 1)]
    comps = {}
    for v in interior:
        comps.setdefault(find(v), []).append(v)
    return g, sorted((len(v) for v in comps.values()), reverse=True)


def cm_counts(bound=62):
    """Campolina-Mailybaev range: coprime 1<=a<b<=bound, and how many
    have root lambda >= 1.05 (exact sign of P_{b,a}(21/20) <= 0)."""
    total = ge = 0
    examples = []
    x = Fraction(21, 20)
    for b in range(2, bound + 1):
        for a in range(1, b):
            if igcd(a, b) != 1:
                continue
            total += 1
            if peval(trinomial(b, a), x) <= 0:
                ge += 1
                examples.append((a, b))
    return total, ge, examples


# ----------------------------------------------------------------------
# Pieces of the proof of Lemma C, checked exactly.
# ----------------------------------------------------------------------

def step5_solutions(amax=300):
    """Step 5 multiset equation {a, b+1, 1, e} = {a+1, b+2, b, 2}
    with a > b >= 1, e >= 1: all solutions with a <= amax."""
    sols = []
    for a in range(2, amax + 1):
        for b in range(1, a):
            # e is forced: max of RHS is a+1 (since b+2 <= a+1)
            for e in (a + 1,):
                if sorted([a, b + 1, 1, e]) == sorted([a + 1, b + 2, b, 2]):
                    sols.append((a, b, e))
    return sols


def phi6_divides(a, b):
    """Does Phi_6 divide P_{a,b} (coprime a > b >= 1)?  Lemma 3.4
    remark: iff (a, b) = (1, 2) or (5, 4) mod 6."""
    return not pmod(trinomial(a, b), PHI6)


def below_105_thresholds():
    """Smallest d with rho^{1/d} < 1.05, phi^{1/d} < 1.05,
    2^{1/d} < 1.05, decided with rational enclosures:
    rho^{1/d} < 21/20 iff rho < (21/20)^d, using an enclosure of rho
    (resp. phi) narrow enough to decide; 2 < (21/20)^d directly."""
    out = {}
    # rho enclosure from P_{3,1}; phi from P_{2,1}
    for name, (n, m) in (("rho", (3, 1)), ("phi", (2, 1))):
        lo, hi = root_enclosure(n, m, bits=60)
        d = 1
        while not (hi < Fraction(21, 20) ** d):
            d += 1
        # certify minimality: lo >= (21/20)^{d-1}
        assert lo >= Fraction(21, 20) ** (d - 1)
        out[name] = d
    d = 1
    while not (2 < Fraction(21, 20) ** d):
        d += 1
    out["two"] = d
    return out


def rational_base_relations(p, q):
    """Complete T(x) for rational x = p/q > 1, by the same M, K bound
    argument with exact Fraction checks (no gcd needed)."""
    x = Fraction(p, q)
    if x <= 1:
        raise ValueError("need x > 1")
    M, K = _relation_bounds(x)
    T = []
    for m in range(0, M):
        for k in range(1, K):
            if x ** (m + k) - x ** m == 1:
                T.append((m + k, m))
    return tuple(sorted(T)), (M, K)


# ----------------------------------------------------------------------
# Numeric exploration (floats, labelled as such): how close can a
# k-point set come to being admissible for a given base x?  Defect =
# max over pairs of |log_x(distance) - nearest integer| after
# normalising the smallest gap exponent search over bounded gap
# exponent patterns.  Zero defect = admissible pattern.
# ----------------------------------------------------------------------

def defect_numeric(x, gaps):
    """gaps: tuple of gap exponents (floats are x**e).  Defect of the
    resulting point set: max distance of log_x(window sum) to Z."""
    import math
    pts = [0.0]
    for e in gaps:
        pts.append(pts[-1] + x ** e)
    worst = 0.0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            t = math.log(pts[j] - pts[i]) / math.log(x)
            worst = max(worst, abs(t - round(t)))
    return worst


def best_defect_numeric(x, size, erange=range(-4, 5)):
    """Min defect over gap-exponent patterns with first gap exponent
    normalised to 0 and remaining exponents in erange (float search)."""
    best = (float("inf"), None)
    for rest in product(erange, repeat=size - 2):
        gaps = (0,) + rest
        d = defect_numeric(x, gaps)
        if d < best[0]:
            best = (d, gaps)
    return best
