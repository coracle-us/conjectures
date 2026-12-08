#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2603.02031 (ZERO floats, zero repo code reuse).
Derived directly from formal-papers-audit/play_b/specs/2603.02031.md and withappendices.tex.
"""

from fractions import Fraction
import math


def gf2_rank(rows):
    """Exact rank over GF(2) of a list of binary row vectors."""
    if not rows:
        return 0
    nrows = len(rows)
    ncols = len(rows[0])
    mat = [r[:] for r in rows]
    rank = 0
    for col in range(ncols):
        pivot = None
        for r in range(rank, nrows):
            if mat[r][col] == 1:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        for r in range(nrows):
            if r != rank and mat[r][col] == 1:
                mat[r] = [mat[r][j] ^ mat[rank][j] for j in range(ncols)]
        rank += 1
    return rank


def exp_neg_upper_bound(x_frac, terms=120):
    """Rigorous exact rational UPPER bound for e^{-x} when x = x_frac > 0.
    Uses e^{-x} = 1 / e^{x} <= 1 / sum_{k=0}^{terms} x^k / k! since x > 0.
    """
    assert x_frac > 0
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms + 1):
        s += term
        term = term * x_frac / (k + 1)
    return Fraction(1, 1) / s


def exp_neg_lower_bound(x_frac):
    """Rigorous exact rational LOWER bound for e^{-x} when x > 0 using e^x < 1 / ...
    Wait: for alternating Taylor series of e^{-x}, partial sum with ODD last term (negative)
    is a lower bound once |term| is decreasing, i.e., for k >= x!
    Even simpler: e^{-x} = (e^{-x/m})^m where m > x, and for 0 < y < 1,
    1 - y + y^2/2 - y^3/6 < e^{-y}.
    """
    assert x_frac > 0
    m = int(x_frac) + 2
    y = x_frac / m
    assert 0 < y < 1
    lb_step = 1 - y + (y * y) / 2 - (y * y * y) / 6
    assert lb_step > 0
    return lb_step ** m


def verify_appendix_a_mindist_counterexample():
    # M_s = 10, d = 1, d_m = 4
    M_s, d, d_m = 10, 1, 4
    # Realized [10, 1, 4] binary linear code
    m0 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
    assert len(m0) == M_s
    assert sum(m0) == d_m
    assert gf2_rank([[m0[r]] for r in range(M_s)]) == 1

    # H_2(4/10) >= 1 - 1/10 = 9/10 iff 5^10 >= 2^13 * 3^6
    # Proof: -(4/10)log2(2/5) - (6/10)log2(3/5) >= 9/10
    #   <=> log2((5/2)^4 * (5/3)^6) >= 9
    #   <=> 5^10 / (2^4 * 3^6) >= 2^9
    #   <=> 5^10 >= 2^13 * 3^6.
    lhs_int = 5 ** 10
    rhs_int = (2 ** 13) * (3 ** 6)
    assert lhs_int == 9765625 and rhs_int == 5971968
    assert lhs_int > rhs_int

    # Violates Appendix A eq. (mindist): d_m >= (M_s - d)^2 / (2 * M_s)
    claimed_bound = Fraction((M_s - d) ** 2, 2 * M_s)
    assert claimed_bound == Fraction(81, 20)
    assert Fraction(d_m) < claimed_bound

    # Repaired bound (M_s - d)^2 / (4 * M_s) holds
    repaired_bound = Fraction((M_s - d) ** 2, 4 * M_s)
    assert repaired_bound == Fraction(81, 40) <= Fraction(d_m)


def verify_rank_cancellation():
    # [3, 1, 3] repetition code: M_s = 3, d = 1, m = [1,1,1], p = [1,1,1]
    # e = [1,0,0], ep = [1,0,0] -> total error weight 2 < 3 = d_m, yet rank = 1 != 2
    m = [1, 1, 1]
    p = [1, 1, 1]
    e = [1, 0, 0]
    ep = [1, 0, 0]
    assert sum(e) + sum(ep) == 2 < 3
    m_pert = [m[r] ^ e[r] for r in range(3)]
    p_pert = [p[r] ^ ep[r] for r in range(3)]
    aug = [[m_pert[r], p_pert[r]] for r in range(3)]
    assert gf2_rank(aug) == 1 != 2


def verify_theorem1_large_block_counterexample():
    # M_s = 1000, d = 1, pe = 1/50, m0 = 500 ones + 500 zeros -> d_m = 500
    M_s = 1000
    d = 1
    pe = Fraction(1, 50)
    d_m = 500
    assert 100 * d < M_s
    assert M_s * pe == 20 >= 10
    assert pe <= Fraction(1, 10 * (d + 1))
    # H_2(500/1000) = 1 >= 1 - 1/1000
    assert Fraction(1) >= Fraction(1) - Fraction(d, M_s)

    # Error cancellation event: e_1 = e_p != 0 preserves rank <= 1 < 2
    # On each row r, Prob(e_1[r] == e_p[r]) = pe^2 + (1 - pe)^2
    p_row_match = pe ** 2 + (1 - pe) ** 2
    p_row_zero = (1 - pe) ** 2
    assert p_row_match == Fraction(1201, 1250)
    assert p_row_zero == Fraction(2401, 2500)

    # Prob(e_1 = e_p and error != 0) = p_row_match^1000 - p_row_zero^1000
    p_cancel_uncond = p_row_match ** M_s - p_row_zero ** M_s
    # Conditioning denominator P(error != 0) = 1 - p_row_zero^1000 < 1,
    # so conditional failure probability 1 - p_1 >= p_cancel_cond >= p_cancel_uncond.
    p_err = 1 - p_row_zero ** M_s
    p_cancel_cond = p_cancel_uncond / p_err
    assert p_cancel_cond > p_cancel_uncond

    # Rigorous lower bound on e^{-42} vs p_cancel_uncond:
    # Actually compare against exact rational e^{-42} upper bound!
    exp_neg42_ub = exp_neg_upper_bound(Fraction(42), terms=200)
    assert p_cancel_cond > p_cancel_uncond > exp_neg42_ub

    # Now compute Theorem 1 z^2 (for both factor-2 and factor-4):
    for factor in (2, 4):
        num = Fraction(M_s - d) ** 2 - factor * (M_s ** 2) * (d + 1) * pe
        den_sq = (factor * M_s * (d + 1)) ** 2 * M_s * pe * (1 - pe)
        assert num > 0
        z_sq = (num * num) / den_sq
        # Verify z > 20, i.e., z_sq > 400
        assert z_sq > 400
        # For z > 20, standard Gaussian tail bound gives Q(z) <= (1/2) * exp(-z^2/2) < exp(-200)
        exp_neg200_ub = exp_neg_upper_bound(Fraction(200), terms=600)
        assert Fraction(1, 2) * exp_neg200_ub < exp_neg42_ub < p_cancel_cond
        # Hence p_1 <= 1 - p_cancel_cond < 1 - Q(z) = Phi(z)


def verify_suitability_and_appendix_b():
    # Suitability strict vs <= (withappendices.tex L143 vs L350)
    n, t2, t1 = 2, 1, Fraction(1, 2)
    r = [Fraction(0), Fraction(1)]
    unreliable = sum(1 for x in r if abs(x) < t1)
    assert unreliable == 1
    assert unreliable <= t2 and not (unreliable < t2)

    # Appendix B remainder exponent: (1 - p)^(1 - t2) vs (1 - p)^(n - 1 - t2)
    n_b, t2_b, p_u = 4, 2, Fraction(1, 2)
    # Exact check of eq. (385)-(391) identity
    lhs = sum(
        (n_b - k) * math.comb(n_b, k) * (p_u ** k) * ((1 - p_u) ** (n_b - k))
        for k in range(t2_b + 1)
    )
    F_t2_n1 = sum(
        math.comb(n_b - 1, k) * (p_u ** k) * ((1 - p_u) ** (n_b - 1 - k))
        for k in range(t2_b + 1)
    )
    F_t2m1_n1 = sum(
        math.comb(n_b - 1, k) * (p_u ** k) * ((1 - p_u) ** (n_b - 1 - k))
        for k in range(t2_b)
    )
    rem_exact = math.comb(n_b - 1, t2_b) * (p_u ** t2_b) * ((1 - p_u) ** (n_b - 1 - t2_b))
    assert lhs == n_b * (1 - p_u) * F_t2_n1
    assert F_t2_n1 == F_t2m1_n1 + rem_exact
    # Paper's typo exponent (1 - t2) != (n - 1 - t2)
    assert (1 - p_u) ** (1 - t2_b) == Fraction(2, 1)
    assert (1 - p_u) ** (n_b - 1 - t2_b) == Fraction(1, 2)
    assert (1 - p_u) ** (1 - t2_b) != (1 - p_u) ** (n_b - 1 - t2_b)


if __name__ == "__main__":
    verify_appendix_a_mindist_counterexample()
    verify_rank_cancellation()
    verify_theorem1_large_block_counterexample()
    verify_suitability_and_appendix_b()
    print("ALL_CHECKS_PASSED_2603_02031")
