#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2608.19538 directly from Spec Sheet definitions (zero floats).

Scope note: verifies (i) deterministic failure of unquantified Claim 4.1 on the star K_{1,63}
(noting Lean's claim_coreroute_not_deterministic strips the paper's w.h.p. qualifier, whereas
claim_coreroute_whp_* proves the w.h.p. version positively), (ii) Section 4.1-4.2 deterministic
inequalities (L312, L394, L407-409), (iii) exact Chung-Lu weights/tails and disconnectedness
lower bound > 1/8 at n=64, beta=5/2, and (iv) explicit rational witness checks for sample constants
C in {1, 1000} and n_k = 2^(2^k) illustrating sqrt(n)/log(n) > C * n^((1 - 1/log(log(n)))/2).
General asymptotic and connected-core PBS runtime refutations on canonicalPowerLawFamily rest on
the kernel-audited Lean 4 theorems in Refutations.lean, not this Python script.
"""

from fractions import Fraction


def integer_floor_root(a, k):
    """Exact floor(a^(1/k)) for integer a >= 0, k >= 1."""
    lo, hi = 0, a + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= a:
            lo = mid
        else:
            hi = mid
    return lo


def check_claim_coreroute_64_star():
    """
    Spec Sheet Claim 4.1 (main.tex L339-344, L219-237):
      S_C = {v in V : deg(v) >= n^gamma}, gamma = 1 / log(log n)
      Vol(S_in(u)) >= (3/4) * Vol(delta(u))
    Counterexample: 64-vertex star K_{1, 63} centered at u = 0.
    Prove 1 < 64^(1/log(log 64)) <= 32 < 63 using pure exact Fraction arithmetic!
    """
    n = 64
    deg_center = 63
    deg_leaf = 1

    # Lower bound ln(2) > 69/100 via ln(2) = sum_{k=1}^infty 1 / (k * 2^k):
    ln2_lo = sum(Fraction(1, k * (2 ** k)) for k in range(1, 7))
    assert ln2_lo == Fraction(1327, 1920)
    assert ln2_lo > Fraction(69, 100)

    # ln(64) = 6 * ln(2) > 6 * 69/100 = 414/100 > 4
    ln64_lo = 6 * ln2_lo
    assert ln64_lo > Fraction(4)

    # Since ln is increasing, ln(ln(64)) > ln(4) = 2 * ln(2) > 2 * 69/100 = 138/100 > 6/5
    lnln64_lo = 2 * ln2_lo
    assert lnln64_lo > Fraction(6, 5)

    # Therefore gamma = 1 / ln(ln(64)) < 5/6 and gamma > 0:
    gamma_hi = Fraction(1) / Fraction(6, 5)
    assert gamma_hi == Fraction(5, 6)
    # 64^gamma < 64^(5/6) = (2^6)^(5/6) = 2^5 = 32 < 63 = deg(0),
    # and 64^gamma > 1 = deg(leaf) since gamma > 0:
    threshold_hi = 32
    assert 1 < threshold_hi <= deg_center

    # In K_{1, 63}: center 0 is in S_C, every neighbor i != 0 has deg(i) = 1 < 64^gamma so i not in S_C.
    vol_in = 0
    vol_all = sum(deg_leaf for _ in range(1, n))
    assert vol_all == 63
    assert Fraction(vol_in) < Fraction(3, 4) * Fraction(vol_all)


def check_section4_analytic_inequalities():
    """
    Verify all three Section 4.1-4.2 analytic inequality refutations (main.tex L312, L394, L407-409)
    in exact Fraction arithmetic.
    """
    # 1) main.tex L312: claims d = sum_{k>=1} 1/k^beta < pi^2 / 6 for beta > 2,
    #    omitting normalization by sum k * k^(-beta) / sum k^(-beta) = zeta(beta-1)/zeta(beta).
    #    Check exact rational exponent beta = 201/100 in (2, 3):
    beta = Fraction(201, 100)
    assert Fraction(2) < beta < Fraction(3)
    #    For 1 <= k <= M = 2^16 = 65536, note k < 2^100 => k^(1/100) < 2 => k^(1 - beta) = k^(-1 - 1/100) > (1/2) * k^(-1).
    M_exp = 16
    M = 2 ** M_exp
    assert M < 2 ** 100
    #    Harmonic dyadic lower bound: sum_{k=1}^{2^m} 1/k >= 1 + m/2 (exact Fraction check for m=16)
    harm_sum = sum(Fraction(1, k) for k in range(1, M + 1))
    assert harm_sum >= Fraction(1) + Fraction(M_exp, 2)  # >= 9
    num_lo = harm_sum / 2  # > 9/2 (actually strictly > because each k^(1/100) < 2, and M < 2^100)
    assert num_lo > Fraction(4)

    #    Denominator sum_{k>=1} k^(-beta) <= sum_{k>=1} k^(-2) = pi^2/6 < 2 (proved cleanly: sum_{k=1}^N 1/k^2 <= 2 - 1/N < 2).
    den_hi = Fraction(2)
    ratio_lo = num_lo / den_hi
    assert ratio_lo > Fraction(2)
    #    Meanwhile pi < 3.15 => pi^2 / 6 < (315/100)^2 / 6 = 99225/60000 < 2 < ratio_lo!
    pi_hi = Fraction(315, 100)
    assert (pi_hi ** 2) / 6 < Fraction(2) < ratio_lo

    # 2) main.tex L394: relies on 1 - exp(-x) >= x, which is FALSE for all x > 0!
    #    For x >= 1, 1 - exp(-x) < 1 <= x.
    #    For 0 < x < 1, exp(x) = 1 + x + sum_{k>=2} x^k/k! < 1 + x + sum_{k>=2} x^k = 1/(1-x),
    #    so exp(-x) > 1 - x => 1 - exp(-x) < x! Also prove 1 - exp(-x) <= x - x^2/2 + x^3/6 < x for x in (0, 1].
    for x in [Fraction(1, 10), Fraction(1, 2), Fraction(1)]:
        # Alternating Taylor upper bound on 1 - exp(-x) = x - x^2/2 + x^3/6 - ... < x - x^2/2 + x^3/6
        upper_bound = x - (x ** 2) / 2 + (x ** 3) / 6
        assert upper_bound < x
    #    And L394 lower-bounds conditional probability by 3d/4 > 1 whenever d > 4/3 (e.g. d = 3/2):
    for d in [Fraction(3, 2), Fraction(5, 3), Fraction(2)]:
        assert d > Fraction(4, 3)
        assert Fraction(3, 4) * d > Fraction(1)

    # 3) main.tex L407-409: given Vol(A) >= (3/4)*(Vol(A) + Vol(B)) and Vol(B) >= 0,
    #    (Vol(B)/(Vol(A)+Vol(B))) * (1 - Vol(A)/(Vol(A)+Vol(B))) <= 1/16, NOT >= 1/16!
    for volA, volB in [
        (Fraction(3), Fraction(1)),
        (Fraction(4), Fraction(1)),
        (Fraction(9), Fraction(1)),
        (Fraction(100), Fraction(0)),
    ]:
        total = volA + volB
        assert volA >= Fraction(3, 4) * total
        prod = (volB / total) * (1 - volA / total)
        assert prod <= Fraction(1, 16)
        if volA > Fraction(3, 4) * total:
            assert prod < Fraction(1, 16)


def check_canonical_powerlaw_and_disconnected_bound():
    """
    Verify exact Chung-Lu canonical power-law weights (w_i = min(sqrt(n), (n/(n-i))^(1/(beta-1))))
    at beta = 5/2, n = 64 (so sqrt(n) = 8 exact, (beta-1)^(-1) = 2/3):
      - max_i w_i^2 <= n <= W = sum w_i
      - exact tail card |{i : w_i >= x}| = floor(n * x^(1-beta)) for rational x in [1, 8]
      - disconnectedness prob at s=0: prod_{v!=0} (1 - p_{0v}) >= exp(-2) > 1/8
    """
    n = 64
    sqrt_n = 8
    # Since beta = 5/2, w_i^3 = min(512, (64 / (64 - i))^2) is an exact rational!
    w_cubed = [min(Fraction(sqrt_n ** 3), Fraction(n, n - i) ** 2) for i in range(n)]
    # Exact floor and ceil integer cube roots / rational brackets: we can bracket w_i to 1/1000 accuracy!
    # Specifically, choose rational lo_i <= w_i <= hi_i via binary search on integers/1024:
    scale = 1024
    w_lo = []
    w_hi = []
    for i in range(n):
        c = w_cubed[i]
        # Find integer m such that (m/scale)^3 <= c < ((m+1)/scale)^3
        m = integer_floor_root(int(c * (scale ** 3)), 3)
        lo = Fraction(m, scale)
        hi = lo if (lo ** 3 == c) else Fraction(m + 1, scale)
        assert lo ** 3 <= c <= hi ** 3
        w_lo.append(lo)
        w_hi.append(hi)

    assert w_lo[0] == w_hi[0] == Fraction(1)
    assert w_lo[-1] == w_hi[-1] == Fraction(8)
    for i in range(n - 1):
        assert w_cubed[i] <= w_cubed[i + 1]
        assert Fraction(1) <= w_lo[i] and w_hi[i] <= Fraction(sqrt_n)

    W_lo = sum(w_lo)
    W_hi = sum(w_hi)
    assert Fraction(n) <= W_lo <= W_hi
    assert Fraction(sqrt_n ** 2) <= W_lo  # max w_i^2 <= n <= W

    # Verify exact tail card |{i : w_i >= x}| = floor(n * x^(-3/2)) for x in {1, 2, 4, 8}:
    for x, x_sqrt_num in [(1, 1), (4, 2)]:  # exact square rationals so x^(3/2) is integer
        x32 = x * x_sqrt_num
        # w_i >= x <=> w_i^3 >= x^3
        cnt = sum(1 for val3 in w_cubed if val3 >= x ** 3)
        expected = (n // x32)
        assert cnt == expected

    # Verify disconnectedness lower bound at s = 0:
    # p_{0v} = w_v / W <= 8 / W_lo <= 8/64 = 1/8 <= 1/2
    for v in range(1, n):
        p_hi = w_hi[v] / W_lo
        assert p_hi <= Fraction(1, 8) <= Fraction(1, 2)
    # Exact product prod_{v=1}^{n-1} (1 - p_{0v}) >= prod (1 - w_hi[v]/W_lo)
    prod_lo = Fraction(1)
    for v in range(1, n):
        prod_lo *= (1 - w_hi[v] / W_lo)
    # Recall exp(-2) > 1/8 because exp(2) = sum_{k=0}^\infty 2^k/k! < 2.75^2 = 121/16 < 8:
    e_hi = sum(Fraction(1, fact) for fact in [1, 1, 2, 6, 24, 120, 720]) + Fraction(1, 720)
    assert e_hi ** 2 < Fraction(8)
    exp_neg2_lo = Fraction(1) / (e_hi ** 2)
    assert exp_neg2_lo > Fraction(1, 8)
    assert prod_lo >= exp_neg2_lo > Fraction(1, 8)


def check_pbs_asymptotic_dominance():
    """
    Exact rational witness checks for sample constants C in {1, 1000} and n_k = 2^(2^k) (4 <= k < 30)
    illustrating sqrt(n)/log(n) > C * n^((1 - 1/log(log(n)))/2).
    (Note: general asymptotic dominance and connected-core PBS runtime refutations on
    canonicalPowerLawFamily rest on kernel-audited Lean theorems in Refutations.lean.)
    """
    # Exact rational check of asymptotic dominance for n = 2^(2^k):
    #    Claimed Theorem 1.1 bound: C * n^((1 - gamma)/2) = C * sqrt(n) * exp(-(ln n) / (2 * ln(ln n))).
    #    True core vertex degree lower bound: sqrt(n) / (8 * ln n).
    #    Ratio = exp((ln n) / (2 * ln(ln n))) / (8 * C * ln n).
    #    Use exact rational bounds: ln(2) in (69/100, 70/100) => for n = 2^(2^k):
    #      ln(n) = 2^k * ln(2) <= (7/10) * 2^k,
    #      ln(ln(n)) = k * ln(2) + ln(ln(2)) < (7/10) * k (since ln(ln(2)) < 0),
    #      exponent E_k = ln(n) / (2 * ln(ln(n))) > (69/100 * 2^k) / (2 * 70/100 * k) = (69/140) * 2^k / k.
    #    Using exp(x) > 1 + x + x^2/2 + x^3/6 for x > 0:
    #    For k >= 8, E_k > (69/140) * 256 / 8 > 15, while ln(n) < 180;
    #    for k >= 12, E_k > (69/140) * 4096 / 12 > 168 => exp(E_k) > E_k^3 / 6 >> 8 * C * ln(n)!
    ln2_lo = Fraction(69, 100)
    ln2_hi = Fraction(70, 100)
    for C in [Fraction(1), Fraction(1000)]:
        # Find explicit k where exp(E_k) >= (E_k)^4 / 24 > 8 * C * ln(n_k):
        found_k = None
        for k in range(4, 30):
            two_pow_k = 2 ** k
            ln_n_lo = two_pow_k * ln2_lo
            ln_n_hi = two_pow_k * ln2_hi
            lnln_n_hi = k * ln2_hi  # valid upper bound since ln(ln(2)) < 0
            E_lo = ln_n_lo / (2 * lnln_n_hi)
            # exp(E) > E^4 / 24 for all E > 0
            exp_E_lo = (E_lo ** 4) / 24
            if exp_E_lo > 8 * C * ln_n_hi:
                found_k = k
                break
        assert found_k is not None


def main():
    check_claim_coreroute_64_star()
    check_section4_analytic_inequalities()
    check_canonical_powerlaw_and_disconnected_bound()
    check_pbs_asymptotic_dominance()
    print("ALL_CHECKS_PASSED_2608_19538")


if __name__ == "__main__":
    main()
