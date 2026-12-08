#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.06150 (v1 and v2) directly from Spec Sheet definitions (zero floats)."""

from fractions import Fraction
import math


def verify_definition1_partition_word():
    # Definition 1 (defpren1): ordered first occurrences vs w_k <= k (1-indexed)
    w = [1, 1, 3, 2]
    assert all(1 <= w[k] <= k + 1 for k in range(len(w)))
    assert w.index(3) < w.index(2)  # violates ordered first occurrences!

    w2 = [2]
    # Ordered first occurrences holds vacuously (only one distinct element), yet w_1 = 2 > 1
    assert w2[0] > 1


def fibonacci_word_morphism(n_iters):
    w = "0"
    for _ in range(n_iters):
        w = "".join("01" if ch == "0" else "0" for ch in w)
    return w


def fibonacci_word_mechanical(length):
    # Exact Beatty check: floor(n * (1 + sqrt(5))/2) = (n + isqrt(5*n*n)) // 2
    # Since sqrt(5*n^2) is irrational for n >= 1, floor(sqrt(5*n^2)) < sqrt(5*n^2) < floor(...) + 1,
    # so (n + isqrt(5*n*n)) // 2 is EXACTLY floor(n * phi).
    phi_set = set()
    phi_sq_set = set()
    n = 1
    while True:
        f_phi = (n + math.isqrt(5 * n * n)) // 2
        # phi^2 = (3 + sqrt(5)) / 2
        f_phi_sq = (3 * n + math.isqrt(5 * n * n)) // 2
        if f_phi > length and f_phi_sq > length:
            break
        phi_set.add(f_phi)
        phi_sq_set.add(f_phi_sq)
        n += 1
    res = []
    for k in range(length):
        pos = k + 1
        if pos in phi_set:
            assert pos not in phi_sq_set
            res.append("0")
        else:
            assert pos in phi_sq_set
            res.append("1")
    return "".join(res)


def verify_local_pattern_and_fig1():
    w_morph = fibonacci_word_morphism(8)
    assert len(w_morph) >= 50
    w_mech = fibonacci_word_mechanical(50)
    assert w_morph[:50] == w_mech
    assert w_mech[:13] == "0100101001001"

    # Lemma 3.3 & Theorem 3.5(iii) (v2): claims every length-3 factor has one 1 and two 0s
    assert w_mech[4:7] == "101"
    assert w_mech[4:7].count("1") == 2 and w_mech[4:7].count("0") == 1

    # v1 Proposition 2.3 (sec2:proposition3): claims every length-5 factor has two 0s and three 1s
    assert w_mech[0:5] == "01001"
    assert w_mech[0:5].count("0") == 3 and w_mech[0:5].count("1") == 2

    # Figure 1 TikZ constants
    fig1_vertices = [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (9, 3)]
    actual_path = [(n, w_mech[:n].count("1")) for n in range(10)]
    assert actual_path[2] == (2, 1) != fig1_vertices[2]
    fig1_labels = "0100010100"
    assert "000" in fig1_labels
    assert fig1_labels not in w_mech


def verify_derived_words_and_table1():
    # Definition 4 & 5: y_0 = a, y_1 = ab, y_n = y_{n-1} y_{n-2}; q_m = a y_m b
    y = ["a", "ab"]
    for _ in range(2, 15):
        y.append(y[-1] + y[-2])
    q = [None] + ["a" + y[m] + "b" for m in range(1, 14)]
    assert q[2] == "aabab" != "aababa"

    # Exact Table 1 row for m=11 in Y: 144/233 vs printed 0.618025
    ya_11 = Fraction(y[11].count("a"), len(y[11]))
    assert ya_11 == Fraction(144, 233)
    printed_11 = Fraction(618025, 1000000)
    assert abs(ya_11 - printed_11) > Fraction(1, 2000000)

    # Exact Table 1 check for q_7: |q_7|_a / |q_7| = 22/36 = 11/18 vs printed 0.605263
    qa_7 = Fraction(q[7].count("a"), len(q[7]))
    assert qa_7 == Fraction(11, 18)
    assert abs(qa_7 - Fraction(605263, 1000000)) > Fraction(1, 200)


def fib_seq(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def lucas_seq(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def verify_theorem_4_2_fib_lucas_series():
    # Theorem 4.2 (fiblucasn1, both v1 and v2):
    # a_k = 2^k * F_{2^k m} / (L_{2^k m} + L_{2^k m}^{-1})
    def a_term(m, k):
        idx = (2 ** k) * m
        F_idx = fib_seq(idx)
        L_idx = Fraction(lucas_seq(idx), 1)
        return Fraction(2 ** k * F_idx, 1) / (L_idx + Fraction(1, 1) / L_idx)

    def T_term(m, k):
        idx = (2 ** k) * m
        F_idx = fib_seq(idx)
        L_idx = Fraction(lucas_seq(idx), 1)
        return Fraction(2 ** k * F_idx, 1) / (L_idx - Fraction(1, 1) / L_idx)

    # Concrete disproof at m=1, k=1
    assert a_term(1, 1) == Fraction(3, 5)
    assert T_term(1, 1) == Fraction(3, 4)
    assert T_term(1, 2) == Fraction(7, 4)
    assert T_term(1, 1) - T_term(1, 2) == Fraction(-1, 1) != a_term(1, 1)

    # Divergence proof check: for all n >= 1, L_n + 1/L_n <= 5 * F_n, so a_k(m) >= 2^k / 5 -> +infinity
    for n in range(1, 65):
        Fn = fib_seq(n)
        Ln = Fraction(lucas_seq(n), 1)
        assert Ln + Fraction(1, 1) / Ln <= 5 * Fn
    for m in range(1, 5):
        for k in range(1, 6):
            assert a_term(m, k) >= Fraction(2 ** k, 5)


def verify_theorem_4_3_and_prop_4_5_pow():
    # F_1 = a, F_2 = ab, F_k = F_{k-1} F_{k-2} (k >= 3)
    F_words = {1: "a", 2: "ab"}
    for k in range(3, 10):
        F_words[k] = F_words[k - 1] + F_words[k - 2]

    def pow_fib(k):
        # Pow(F_k) = a F_k F_{k-1}^2 + ab F_k F_{k+1}^2 in Z<a,b>
        m1 = "a" + F_words[k] + F_words[k - 1] * 2
        m2 = "ab" + F_words[k] + F_words[k + 1] * 2
        res = {}
        res[m1] = res.get(m1, 0) + 1
        res[m2] = res.get(m2, 0) + 1
        return res

    paper_val = {"aabaa": 1, "abababaabaaba": 1}
    p2 = pow_fib(2)
    p3 = pow_fib(3)
    assert p2 == {"aabaa": 1, "abababaaba": 1}
    assert p2 != paper_val
    assert len("abababaaba") == 10 != 13
    assert p2 != p3

    # Strict injectivity of Pow(F_k) for k = 2..8
    seen = [pow_fib(k) for k in range(2, 9)]
    for i in range(len(seen)):
        for j in range(i + 1, len(seen)):
            assert seen[i] != seen[j]

    # Lemma 4.4 / Theorem 4.5 off-by-one check
    assert F_words[2].count("b") == 1 != fib_seq(0)
    assert len(F_words[2]) == 2 != fib_seq(2)
    assert F_words[3].count("a") == 2 != fib_seq(2)
    assert Fraction(F_words[2].count("a"), len(F_words[2])) == Fraction(1, 2) != Fraction(fib_seq(1), fib_seq(2))
    for k in range(1, 9):
        assert F_words[k].count("a") == fib_seq(k)
        assert F_words[k].count("b") == fib_seq(k - 1)
        assert len(F_words[k]) == fib_seq(k + 1)


def main():
    verify_definition1_partition_word()
    verify_local_pattern_and_fig1()
    verify_derived_words_and_table1()
    verify_theorem_4_2_fib_lucas_series()
    verify_theorem_4_3_and_prop_4_5_pow()
    print("ALL_CHECKS_PASSED_2601_06150")


if __name__ == "__main__":
    main()
