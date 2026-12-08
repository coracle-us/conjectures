#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2604.06818 directly from manuscript.tex (zero floats)."""

from fractions import Fraction
from itertools import product


def is_krdf(adj, k, f):
    """manuscript.tex L119-123: for every u with f(u) < k/2 (2*f(u) < k), sum_{v in N[u]} f(v) >= k."""
    n = len(adj)
    for u in range(n):
        if 2 * f[u] < k:
            closed_sum = f[u] + sum(f[v] for v in adj[u])
            if closed_sum < k:
                return False
    return True


def is_ksrdf(adj, k, f):
    """manuscript.tex L119-123: for every u with f(u) < k/2, f(u) + sum_{v in N(u), f(v) > k/2} f(v) >= k."""
    n = len(adj)
    for u in range(n):
        if 2 * f[u] < k:
            strong_sum = f[u] + sum(f[v] for v in adj[u] if 2 * f[v] > k)
            if strong_sum < k:
                return False
    return True


def exact_gamma_k2(k):
    """Exact gamma_k(K_2) and gamma_k^s(K_2) by exhaustive search over {0..k}^2."""
    adj = [[1], [0]]
    min_rdf = min(sum(f) for f in product(range(k + 1), repeat=2) if is_krdf(adj, k, f))
    min_srdf = min(sum(f) for f in product(range(k + 1), repeat=2) if is_ksrdf(adj, k, f))
    return min_rdf, min_srdf


def exact_corona_c4_k1_krdf(k):
    """Exact gamma_k(C_4 o K_1) using cycle-leaf independence."""
    # Vertices 0,1,2,3 form C_4; 4,5,6,7 are leaves attached to 0,1,2,3.
    best = None
    for c in product(range(k + 1), repeat=4):
        total = sum(c)
        ok = True
        for i in range(4):
            prev_i = (i - 1) % 4
            next_i = (i + 1) % 4
            base_i = c[i] + c[prev_i] + c[next_i]
            best_leaf = None
            for l in range(k + 1):
                leaf_ok = (2 * l >= k) or (l + c[i] >= k)
                vert_ok = (2 * c[i] >= k) or (base_i + l >= k)
                if leaf_ok and vert_ok:
                    best_leaf = l
                    break
            if best_leaf is None:
                ok = False
                break
            total += best_leaf
        if ok and (best is None or total < best):
            best = total
    return best


def exact_corona_c4_k1_ksrdf(k):
    """Exact gamma_k^s(C_4 o K_1) using cycle-leaf independence."""
    best = None
    for c in product(range(k + 1), repeat=4):
        total = sum(c)
        ok = True
        for i in range(4):
            prev_i = (i - 1) % 4
            next_i = (i + 1) % 4
            base_i = c[i]
            if 2 * c[prev_i] > k:
                base_i += c[prev_i]
            if 2 * c[next_i] > k:
                base_i += c[next_i]
            best_leaf = None
            for l in range(k + 1):
                leaf_ok = (2 * l >= k) or (2 * c[i] > k and l + c[i] >= k)
                vert_ok = (2 * c[i] >= k) or (base_i + (l if 2 * l > k else 0) >= k)
                if leaf_ok and vert_ok:
                    best_leaf = l
                    break
            if best_leaf is None:
                ok = False
                break
            total += best_leaf
        if ok and (best is None or total < best):
            best = total
    return best


def main():
    # 1. K_2 (n = 2) violates unguarded Theorem 2.3(4) (\label{bound}(4)) for k = 2, 3, 4, 5:
    for k in [2, 3, 4, 5]:
        gk, gks = exact_gamma_k2(k)
        assert gk == k and gks == k
        if k % 2 == 0:
            assert Fraction(gk) > Fraction(3 * k * 2, 8)
            assert Fraction(gks) > Fraction(2 * k * 2, 5)

    # Also K_1 (n = 1) has f(0) >= ceil(k/2), so for k=2..5:
    for k in [2, 3, 4, 5]:
        gk1 = min(f[0] for f in [(v,) for v in range(k + 1)] if is_krdf([[]], k, f))
        assert gk1 == (k + 1) // 2
        if k % 2 == 0:
            assert Fraction(gk1) > Fraction(3 * k, 8)
            assert Fraction(gk1) > Fraction(2 * k, 5)
        else:
            assert Fraction(gk1) > Fraction(3 * k + 5, 8)
            assert Fraction(gk1) > Fraction(2 * (k + 1), 5)

    # 2. C_4 o K_1 (n = 8 >= 3): connected, has a 4-cycle (not a tree), hence cannot be
    # C_5 (order 5 != 8), a {P_4}-branch graph (4*2=8 => base H has 2 vertices => tree),
    # or a {P_4, P_5}-branch graph (4a+5b=8 => a=2,b=0 => tree).
    assert 8 != 5
    solutions_4a_5b = [(a, b) for a in range(3) for b in range(3) if 4 * a + 5 * b == 8]
    assert solutions_4a_5b == [(2, 0)]

    # 3. Theorem 3.5 (\label{3.9}): gamma_k(C_4 o K_1) = A_k * 8 for k = 2, 3 (refutation),
    # while < A_k * 8 for k = 4 (exact boundary):
    assert exact_corona_c4_k1_krdf(2) == 6 == Fraction(3 * 2, 8) * 8
    assert exact_corona_c4_k1_krdf(3) == 10 == Fraction(3 * 3 + 1, 8) * 8
    assert exact_corona_c4_k1_krdf(4) < Fraction(3 * 4, 8) * 8  # strictly less for k=4

    # 4. Theorem 3.4 (\label{3.7}): gamma_k^s(C_4 o K_1) = A_k * 8 for odd k >= 3 and even k >= 8:
    for k in [3, 5, 7, 8, 9, 10]:
        gks = exact_corona_c4_k1_ksrdf(k)
        if k % 2 == 1:
            assert gks == 3 * k + 1 == Fraction(3 * k + 1, 8) * 8
        else:
            assert gks == 3 * k == Fraction(3 * k, 8) * 8

    # While for k in {2, 4, 6}, A_k = 2k/5 so A_k * 8 = 16k/5 > 3k = gamma_k^s(C_4 o K_1):
    for k in [2, 4, 6]:
        gks = exact_corona_c4_k1_ksrdf(k)
        assert gks == 3 * k < Fraction(2 * k, 5) * 8

    print("ALL_CHECKS_PASSED_2604_06818")


if __name__ == "__main__":
    main()
