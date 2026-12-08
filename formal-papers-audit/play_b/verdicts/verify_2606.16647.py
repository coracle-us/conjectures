#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2606.16647 directly from TK_Kim_149_Mod.tex (zero floats)."""

from fractions import Fraction


def q_two_bracket(m):
    # f(x) = 2x + 1, alpha_0 = 0 => f^m(0) - 0 = 2^m - 1
    return (1 << m) - 1


def q_three_bracket(m):
    # f(x) = 3x + 1, alpha_0 = 0 => f^m(0) - 0 = (3^m - 1)/2
    return (3 ** m - 1) // 2


def q_half_bracket(m):
    # f(x) = x/2 + 1, alpha_0 = 0 => f^m(0) - 0 = 2*(1 - 2^{-m})
    return Fraction(2) * (1 - Fraction(1, 1 << m))


def q_factorial(bracket_fn, n):
    res = Fraction(1)
    for k in range(1, n + 1):
        res *= bracket_fn(k)
    return res


def exp_series_bounds(bracket_fn, x, N=40):
    """
    For alternating series (x < 0) with decreasing |term_n|, adjacent partial sums bracket the exact sum!
    For positive x, partial sum + geometric tail bounds the exact sum!
    """
    terms = [Fraction(x) ** n / q_factorial(bracket_fn, n) for n in range(N + 1)]
    if x < 0:
        # Check monotone decreasing magnitude from index where |term| decreases
        s_even = sum(terms[:N])      # N even => upper or lower depending on parity
        s_odd = sum(terms[:N - 1])
        # Verify tail terms strictly decrease in magnitude and alternate in sign
        assert abs(terms[N]) < abs(terms[N - 1])
        # Verify monotone decrease from index 2 onward
        for k in range(2, N):
            assert abs(terms[k + 1]) < abs(terms[k])
        return min(s_even, s_odd), max(s_even, s_odd)
    else:
        lo = sum(terms)
        # Ratio from N onward: next ratio = x / bracket_fn(N+1)
        r = Fraction(x) / bracket_fn(N + 1)
        assert 0 <= r < 1
        # Check bracket_fn is nondecreasing for n >= N+1 (true for 2^n-1, (3^n-1)/2)
        tail_ub = terms[N] * r / (1 - r)
        return lo, lo + tail_ub


def main():
    # 1. Witness 1: qTwoCharPerm (f(x) = 2x+1, alpha_0 = 0, z = 1, n = k = 2)
    # Check Theorem 3.1 & Eq (36): (e_f^{-1/2})^2 * e_f^1 < 1
    e_neg_half_lo, e_neg_half_hi = exp_series_bounds(q_two_bracket, Fraction(-1, 2), N=30)
    e_one_lo, e_one_hi = exp_series_bounds(q_two_bracket, Fraction(1), N=30)
    assert e_neg_half_lo > 0
    assert (e_neg_half_hi ** 2) * e_one_hi < 1, "Expected (e_f^{-1/2})^2 * e_f^1 < 1"

    # Check (e_f^{-1/2})^2 != e_f^{-1} and e_f^{-1} * e_f^1 < 1
    e_neg_one_lo, e_neg_one_hi = exp_series_bounds(q_two_bracket, Fraction(-1), N=30)
    assert e_neg_half_hi ** 2 < e_neg_one_lo or e_neg_half_lo ** 2 > e_neg_one_hi
    assert e_neg_one_hi * e_one_hi < 1

    # Check Theorems 3.3, 3.4, 3.5 on f(x) = 2x+1, alpha_0 = 0, |z| = 1, n = 2:
    # From (a^\dagger a)^2 = (a^\dagger)^2 a^2 + (1)_f(H) a^\dagger a (eq 11 & eq 26):
    # f^{-1}(h) = (h - 1)/2, so {2 brace 1}_f(h) = (1)_f(h) = h - (h - 1)/2 = (h + 1)/2.
    # At h = alpha_0 + |z|^2 = 0 + 1 = 1: {2 brace 1}_f(1) = 1, {2 brace 2}_f(1) = 1.
    # Thus phi_{2,f}(1)(1) = {2 brace 0}_f(1) + {2 brace 1}_f(1)*1 + {2 brace 2}_f(1)*1 = 0 + 1 + 1 = 2.
    phi_2_f_at_1 = Fraction(0) + Fraction(1 + 1, 2) * 1 + Fraction(1) * 1
    assert phi_2_f_at_1 == 2

    # Meanwhile, sum_{n>=0} ([n]_f(0))^2 / [n]_f(0)! = 3 * e_f^1:
    # Verify partial identity up to N=25:
    # sum_{n=0}^N (2^n - 1)^2 / [n]_f(0)! = 3 * sum_{m=0}^{N-2} 1/[m]_f(0)! + 2/[N-1]_f(0)! + 1/[N-1]_f(0)!?
    # Exact: for n >= 1, (2^n - 1)^2 / [n]_f! = (2^n - 1) / [n-1]_f! = (2*(2^{n-1}-1) + 1) / [n-1]_f!
    #   = 2 / [n-2]_f! (for n >= 2) + 1 / [n-1]_f!
    # Summing n=1..N: 2 * sum_{m=0}^{N-2} 1/[m]_f! + sum_{m=0}^{N-1} 1/[m]_f! -> 3 * e_f^1!
    N_check = 25
    lhs_sum = sum(Fraction(q_two_bracket(n) ** 2) / q_factorial(q_two_bracket, n) for n in range(N_check + 1))
    rhs_exact_check = (
        2 * sum(Fraction(1) / q_factorial(q_two_bracket, m) for m in range(N_check - 1))
        + sum(Fraction(1) / q_factorial(q_two_bracket, m) for m in range(N_check))
    )
    assert lhs_sum == rhs_exact_check
    # Hence <1 | N_f^2 | 1> = (3 * e_f^1) / e_f^1 = 3 != 2 = phi_{2,f}(1)(1)!
    # And in Theorem 3.5: e_f^{-1} * (3 * e_f^1) > 2 (let's check exact lower bound):
    assert 3 * e_neg_one_lo * e_one_lo > 2

    # 2. Witness 2: qThreeCharPerm (f(x) = 3x+1, alpha_0 = 0, z = 2): e_f^{-2} < 0!
    # Check partial sum at N=30 (note at n=0: 1, n=1: -2, n=2: 4/4=1, n=3: -8/52, ... decreases from n=1):
    # Wait: term_0=1, term_1=-2, term_2=4/(1*4)=1, term_3=-8/(4*13)=-2/13, term_4=16/(52*40)
    t3 = [Fraction(-2) ** n / q_factorial(q_three_bracket, n) for n in range(20)]
    for k in range(1, 19):
        assert abs(t3[k + 1]) < abs(t3[k])
    # Sum up to k=3 is 1 - 2 + 1 - 2/13 = -2/13 < 0, and next terms (4 - 5, 6 - 7, ...) come in positive+negative pairs:
    # Actually partial sum at odd k=3 is -2/13, at k=4 is -2/13 + 16/2080 < 0! Wait: since terms decrease from k=1,
    # even partial sums are UPPER bounds on tail from k=2:
    # 1 - 2 + 1 - 2/13 + 16/2080 = -2/13 + 1/130 = -19/130 < 0!
    e3_neg2_ub = sum(t3[:5])  # ends at positive term t3[4], so this is a strict UPPER bound!
    assert e3_neg2_ub < 0

    # 3. Witness 3: qHalfCharPerm (f(x) = x/2 + 1, alpha_0 = 0, z = 2):
    # [m]_f(0) < 2 for all m, so [n]_f(0)! < 2^n, hence 4^n / [n]_f(0)! > 2^n -> diverges!
    for n in range(1, 15):
        assert q_half_bracket(n) < 2
        assert Fraction(4 ** n) / q_factorial(q_half_bracket, n) > Fraction(2 ** n)

    print("ALL_CHECKS_PASSED_2606_16647")


if __name__ == "__main__":
    main()
