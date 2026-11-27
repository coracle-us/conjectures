#!/usr/bin/env python3
r"""
Exact arbitrary-precision matroid, geometric lattice, chain/Chow polynomial,
and exact Sturm real-rootedness engine.
Zero floating-point reliance for all certifications.
"""
from fractions import Fraction
from math import gcd, comb
from itertools import combinations


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_deriv(p):
    if len(p) <= 1:
        return [0]
    return [i * p[i] for i in range(1, len(p))]


def poly_primitive(p):
    """Scale a rational polynomial to a primitive integer polynomial preserving sign of leading coeff."""
    p = poly_trim(p)
    if all(c == 0 for c in p):
        return [0]
    fr = [c if isinstance(c, Fraction) else Fraction(c) for c in p]
    den_lcm = 1
    for c in fr:
        d = c.denominator
        den_lcm = den_lcm * d // gcd(den_lcm, d)
    ints = [int(c * den_lcm) for c in fr]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    if g > 1:
        ints = [x // g for x in ints]
    return ints


def poly_divmod_frac(a, b):
    """Exact polynomial division over Q; returns (q, r) with deg(r) < deg(b)."""
    a = [Fraction(c) for c in poly_trim(a)]
    b = [Fraction(c) for c in poly_trim(b)]
    assert b[-1] != 0
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b:
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - deg_b)
    r = list(a)
    lb = b[-1]
    for i in range(len(a) - 1, deg_b - 1, -1):
        if r[i] != 0:
            coef = r[i] / lb
            q[i - deg_b] = coef
            for j in range(deg_b + 1):
                r[i - deg_b + j] -= coef * b[j]
    return poly_trim(q), poly_trim(r)


def poly_gcd_int(a, b):
    a = poly_primitive(a)
    b = poly_primitive(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_frac(a, b)
        a, b = b, poly_primitive(r)
    if a[-1] < 0:
        a = [-x for x in a]
    return a


def is_real_rooted_sturm(coeffs):
    """
    100% exact arbitrary-precision Sturm sequence test for whether a polynomial
    p(t) = sum coeffs[i] t^i with rational/integer coefficients has ONLY REAL roots.
    Returns (bool_is_real_rooted, num_distinct_real_roots, squarefree_degree).
    """
    p = poly_primitive(coeffs)
    deg = len(p) - 1
    if deg <= 1:
        return True, deg, deg
    if p[-1] < 0:
        p = [-x for x in p]

    dp = poly_deriv(p)
    g = poly_gcd_int(p, dp)
    if len(g) > 1:
        sf_q, sf_r = poly_divmod_frac(p, g)
        assert len(sf_r) == 1 and sf_r[0] == 0
        sf = poly_primitive(sf_q)
        if sf[-1] < 0:
            sf = [-x for x in sf]
    else:
        sf = p

    sf_deg = len(sf) - 1
    if sf_deg <= 1:
        return True, deg, deg

    sturm = [sf, poly_primitive(poly_deriv(sf))]
    while len(sturm[-1]) > 1:
        _, r = poly_divmod_frac(sturm[-2], sturm[-1])
        if len(r) == 1 and r[0] == 0:
            break
        neg_r = [-x for x in poly_primitive(r)]
        sturm.append(neg_r)

    def sign_changes(seq):
        nz = [s for s in seq if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    signs_pos = [1 if s[-1] > 0 else -1 for s in sturm]
    signs_neg = [(1 if s[-1] > 0 else -1) * (1 if (len(s) - 1) % 2 == 0 else -1) for s in sturm]
    num_distinct_real = sign_changes(signs_neg) - sign_changes(signs_pos)
    return (num_distinct_real == sf_deg), num_distinct_real, sf_deg


def check_unimodal(coeffs):
    """Returns (is_unimodal, list_of_strict_dips [(k, c[k-1], c[k], c[k+1])])."""
    n = len(coeffs)
    dips = []
    decreasing = False
    for i in range(1, n):
        if coeffs[i] < coeffs[i - 1]:
            decreasing = True
        elif coeffs[i] > coeffs[i - 1] and decreasing:
            dips.append((i - 1, coeffs[i - 2] if i >= 2 else None, coeffs[i - 1], coeffs[i]))
    return (len(dips) == 0), dips


def check_log_concave(coeffs):
    """Returns (is_lc, list_of_failures [(k, c[k]^2 - c[k-1]*c[k+1])])."""
    fails = []
    for k in range(1, len(coeffs) - 1):
        diff = coeffs[k] * coeffs[k] - coeffs[k - 1] * coeffs[k + 1]
        if diff < 0:
            fails.append((k, diff))
    return (len(fails) == 0), fails


def check_ulc(coeffs):
    """Ultra-log-concavity / Newton inequalities: (c_k / C(d,k))^2 >= (c_{k-1}/C(d,k-1))*(c_{k+1}/C(d,k+1))."""
    d = len(coeffs) - 1
    fails = []
    for k in range(1, d):
        lhs = coeffs[k] * coeffs[k] * comb(d, k - 1) * comb(d, k + 1)
        rhs = coeffs[k - 1] * coeffs[k + 1] * comb(d, k) * comb(d, k)
        if lhs < rhs:
            fails.append((k, lhs - rhs))
    return (len(fails) == 0), fails


class SimpleMatroid:
    """
    Represents a simple finite matroid M on ground set {0, ..., n-1}
    via its lattice of flats grouped by rank:
      flats_by_rank[r] = list of int bitmasks representing flats of rank r.
    """
    def __init__(self, n, flats_by_rank):
        self.n = n
        self.rank = len(flats_by_rank) - 1
        self.flats_by_rank = [sorted(set(layer)) for layer in flats_by_rank]
        self._flat_to_idx = {}
        self.all_flats = []
        self.flat_ranks = []
        for r, layer in enumerate(self.flats_by_rank):
            for f in layer:
                self._flat_to_idx[f] = len(self.all_flats)
                self.all_flats.append(f)
                self.flat_ranks.append(r)

    def verify_axioms(self):
        r"""
        Zero-trust verification of simple matroid flat axioms:
        (F1) E is a flat; empty set is a flat (rank 0); every singleton {e} is a rank-1 flat (simple).
        (F2) Intersection of any two flats is a flat.
        (F3) Covering partition axiom: for every flat F and element e not in F,
             there is a UNIQUE flat G of rank rk(F)+1 containing F U {e}
             (equivalently, flats covering F partition E \ F).
        """
        full = (1 << self.n) - 1
        all_set = set(self.all_flats)
        if 0 not in all_set or full not in all_set:
            return False, "Missing 0 or E"
        if self.flats_by_rank[0] != [0]:
            return False, "Rank 0 must be {empty}"
        if self.flats_by_rank[self.rank] != [full]:
            return False, "Top rank must be {E}"
        expected_atoms = sorted(1 << i for i in range(self.n))
        if self.flats_by_rank[1] != expected_atoms:
            return False, "Not simple (rank-1 flats != singletons)"
        for i in range(len(self.all_flats)):
            fi = self.all_flats[i]
            for j in range(i + 1, len(self.all_flats)):
                if (fi & self.all_flats[j]) not in all_set:
                    return False, f"Not closed under intersection: {bin(fi)} & {bin(self.all_flats[j])}"
        for r in range(self.rank):
            next_layer = self.flats_by_rank[r + 1]
            for f in self.flats_by_rank[r]:
                covered = 0
                for g in next_layer:
                    if (g & f) == f:
                        diff = g ^ f
                        if diff == 0:
                            return False, "Duplicate flat across ranks"
                        if covered & diff:
                            return False, f"Two rank-{r+1} covers of {bin(f)} overlap outside F"
                        covered |= diff
                if covered != (full ^ f):
                    return False, f"Covers of rank-{r} flat {bin(f)} do not partition E\\F"
        return True, "OK"

    def chain_poly_proper(self):
        r"""Exact chain polynomial c_{\bar{L}}(t) = sum_{k=0}^{r-1} c_k t^k on L \ {0hat, 1hat}."""
        r = self.rank
        if r <= 1:
            return [1]
        dp = {}
        total = [0] * r
        total[0] = 1
        for rk in range(1, r):
            for f in self.flats_by_rank[rk]:
                vec = [0] * (rk + 1)
                vec[1] = 1
                for sub_rk in range(1, rk):
                    for g in self.flats_by_rank[sub_rk]:
                        if (g & f) == g:
                            gv = dp[g]
                            for k in range(1, len(gv)):
                                vec[k + 1] += gv[k]
                dp[f] = vec
                for k in range(1, len(vec)):
                    total[k] += vec[k]
        return poly_trim(total)

    def chain_poly_full(self):
        r"""Exact chain polynomial c_L(t) = (1+t)^2 * c_{\bar{L}}(t)."""
        return poly_mul(self.chain_poly_proper(), [1, 2, 1])

    def h_poly_order_complex(self):
        r"""h-polynomial of Delta(\bar{L}): sum_{k=0}^{r-1} c_k t^k (1-t)^{r-1-k}."""
        c = self.chain_poly_proper()
        d = self.rank - 1
        if d <= 0:
            return [1]
        c = c + [0] * (d + 1 - len(c))
        res = [0] * (d + 1)
        for k in range(d + 1):
            if c[k]:
                for j in range(d - k + 1):
                    sign = -1 if (j % 2 == 1) else 1
                    res[k + j] += c[k] * sign * comb(d - k, j)
        return poly_trim(res)

    def chow_poly(self):
        """Exact Chow polynomial H_M(t) via Feichtner-Yuzvinsky monomial basis."""
        r = self.rank
        if r <= 1:
            return [1]
        gap_poly = {g: [0] + [1] * (g - 1) for g in range(2, r + 1)}
        dp = {}
        total = [1]
        for rk in range(2, r + 1):
            for f in self.flats_by_rank[rk]:
                vec = list(gap_poly[rk])
                for sub_rk in range(2, rk - 1):
                    gp = gap_poly[rk - sub_rk]
                    for g in self.flats_by_rank[sub_rk]:
                        if (g & f) == g:
                            vec = poly_add(vec, poly_mul(dp[g], gp))
                dp[f] = vec
                total = poly_add(total, vec)
        return poly_trim(total)

    def aug_chow_poly(self):
        r"""Exact augmented Chow polynomial \tilde{H}_M(t) via Feichtner-Yuzvinsky basis."""
        r = self.rank
        if r == 0:
            return [1]
        first_poly = {g: [0] + [1] * g for g in range(1, r + 1)}
        gap_poly = {g: [0] + [1] * (g - 1) for g in range(2, r + 1)}
        dp = {}
        total = [1]
        for rk in range(1, r + 1):
            for f in self.flats_by_rank[rk]:
                vec = list(first_poly[rk])
                for sub_rk in range(1, rk - 1):
                    gp = gap_poly[rk - sub_rk]
                    for g in self.flats_by_rank[sub_rk]:
                        if (g & f) == g:
                            vec = poly_add(vec, poly_mul(dp[g], gp))
                dp[f] = vec
                total = poly_add(total, vec)
        return poly_trim(total)


def matroid_from_closure(n, closure_fn):
    """Build SimpleMatroid from a closure function closure_fn(bitmask) -> bitmask."""
    flats_by_rank = [[0]]
    seen = {0}
    while True:
        prev = flats_by_rank[-1]
        nxt = set()
        for f in prev:
            for e in range(n):
                if not (f & (1 << e)):
                    g = closure_fn(f | (1 << e))
                    if g not in seen:
                        nxt.add(g)
        if not nxt:
            break
        nxt_sorted = sorted(nxt)
        for g in nxt_sorted:
            seen.add(g)
        flats_by_rank.append(nxt_sorted)
    return SimpleMatroid(n, flats_by_rank)


def matroid_from_graph(num_verts, edges):
    """Build simple graphic matroid M(G) from simple graph."""
    clean = []
    seen_e = set()
    for u, v in edges:
        if u == v:
            continue
        if u > v:
            u, v = v, u
        if (u, v) not in seen_e:
            seen_e.add((u, v))
            clean.append((u, v))
    m = len(clean)

    def closure(mask):
        parent = list(range(num_verts))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i in range(m):
            if mask & (1 << i):
                a, b = find(clean[i][0]), find(clean[i][1])
                if a != b:
                    parent[a] = b
        res = 0
        for i in range(m):
            if find(clean[i][0]) == find(clean[i][1]):
                res |= (1 << i)
        return res

    return matroid_from_closure(m, closure)


def matroid_from_matrix_fq(cols, p):
    """Build simple linear matroid over F_p (p prime) from column vectors."""
    d = len(cols[0])
    norm_cols = []
    seen = set()
    for col in cols:
        c = [x % p for x in col]
        first = next((i for i, x in enumerate(c) if x != 0), None)
        if first is None:
            continue
        inv = pow(c[first], p - 2, p)
        c = tuple((x * inv) % p for x in c)
        if c not in seen:
            seen.add(c)
            norm_cols.append(c)
    n = len(norm_cols)

    def span_closure(mask):
        basis = []
        for i in range(n):
            if mask & (1 << i):
                v = list(norm_cols[i])
                for piv, b in basis:
                    if v[piv]:
                        f = v[piv]
                        for k in range(piv, d):
                            v[k] = (v[k] - f * b[k]) % p
                piv = next((k for k in range(d) if v[k] != 0), None)
                if piv is not None:
                    inv = pow(v[piv], p - 2, p)
                    v = [(x * inv) % p for x in v]
                    basis.append((piv, v))
        res = 0
        for i in range(n):
            v = list(norm_cols[i])
            for piv, b in basis:
                if v[piv]:
                    f = v[piv]
                    for k in range(piv, d):
                        v[k] = (v[k] - f * b[k]) % p
            if all(x == 0 for x in v):
                res |= (1 << i)
        return res

    return matroid_from_closure(n, span_closure)


def matroid_from_matrix_Q(cols):
    """Build simple linear matroid over Q from column vectors."""
    d = len(cols[0])
    norm_cols = []
    seen = set()
    for col in cols:
        c = [Fraction(x) for x in col]
        first = next((i for i, x in enumerate(c) if x != 0), None)
        if first is None:
            continue
        inv = Fraction(1) / c[first]
        c = tuple(x * inv for x in c)
        if c not in seen:
            seen.add(c)
            norm_cols.append(c)
    n = len(norm_cols)

    def span_closure(mask):
        basis = []
        for i in range(n):
            if mask & (1 << i):
                v = list(norm_cols[i])
                for piv, b in basis:
                    if v[piv] != 0:
                        f = v[piv]
                        for k in range(piv, d):
                            v[k] -= f * b[k]
                piv = next((k for k in range(d) if v[k] != 0), None)
                if piv is not None:
                    inv = Fraction(1) / v[piv]
                    v = [x * inv for x in v]
                    basis.append((piv, v))
        res = 0
        for i in range(n):
            v = list(norm_cols[i])
            for piv, b in basis:
                if v[piv] != 0:
                    f = v[piv]
                    for k in range(piv, d):
                        v[k] -= f * b[k]
            if all(x == 0 for x in v):
                res |= (1 << i)
        return res

    return matroid_from_closure(n, span_closure)


def uniform_matroid(r, n):
    """U_{r,n} simple for r >= 2."""
    flats_by_rank = [[0]]
    for k in range(1, r):
        layer = []
        for comb_idx in combinations(range(n), k):
            m = 0
            for i in comb_idx:
                m |= (1 << i)
            layer.append(m)
        flats_by_rank.append(layer)
    flats_by_rank.append([(1 << n) - 1])
    return SimpleMatroid(n, flats_by_rank)


def truncation(M, k):
    """Truncate M to rank k (1 <= k <= M.rank)."""
    assert 1 <= k <= M.rank
    if k == M.rank:
        return M
    full = (1 << M.n) - 1
    flats = [list(M.flats_by_rank[r]) for r in range(k)]
    flats.append([full])
    return SimpleMatroid(M.n, flats)


if __name__ == "__main__":
    print("=== CALIBRATION ===")
    tests = [
        ("B_3 (U_{3,3})", uniform_matroid(3, 3)),
        ("B_4 (U_{4,4})", uniform_matroid(4, 4)),
        ("K_4 (M(K_4))", matroid_from_graph(4, list(combinations(range(4), 2)))),
        ("Fano F_7", matroid_from_matrix_fq(
            [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)], 2)),
        ("PG(3,2)", matroid_from_matrix_fq(
            [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1) if (a, b, c, d) != (0, 0, 0, 0)], 2)),
    ]
    for name, M in tests:
        ok, _ = M.verify_axioms()
        cp = M.chain_poly_proper()
        hp = M.h_poly_order_complex()
        ch = M.chow_poly()
        rr_c, _, _ = is_real_rooted_sturm(cp)
        rr_ch, _, _ = is_real_rooted_sturm(ch)
        print(f"{name:15s} rk={M.rank} n={M.n:2d} ax={ok} | c_bar={cp} RR={rr_c} | h={hp} | H={ch} RR={rr_ch}")
