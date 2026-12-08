#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2604.06657 (ZERO floats, zero repo code reuse).
Derived directly from formal-papers-audit/play_b/specs/2604.06657.md and bare_jrnl.tex.
"""

from fractions import Fraction


def comm_path_loss_alpha3(r_int):
    """min(1, r^{-3}) for integer distance r >= 1."""
    assert r_int >= 1
    return min(Fraction(1), Fraction(1, r_int ** 3))


def lmmse_denom(l, psi_inner_sq, rho_tr, tau_tr, M, K):
    """d_{mk} = sum_{i=0}^{K-1} l_{mi} |psi_i^H psi_k|^2 + 1/(tau_tr * rho_tr) (bare_jrnl.tex L909)."""
    d = [[Fraction(0)] * K for _ in range(M)]
    noise_term = Fraction(1, tau_tr) / rho_tr
    for m in range(M):
        for k in range(K):
            d[m][k] = sum(l[m][i] * psi_inner_sq[i][k] for i in range(K)) + noise_term
    return d


def uatf_sinr_exact(M, K, N, tau_tr, l, psi_inner_sq, rho_tr, P, k):
    """Exact rational UatF SINR from Gaussian moments of Eq. (13)-(14) (bare_jrnl.tex L940, L960).
    Uses c_{mi} = d_{mi}/l_{mi}^2, Omega_{mi} = l_{mi}^2/d_{mi}, power normalization mu per Eq. (25).
    """
    d = lmmse_denom(l, psi_inner_sq, rho_tr, tau_tr, M, K)
    # Power normalization: 1/mu = (1/M) * sum_{i,m} d_{mi} / l_{mi}^2
    inv_mu = Fraction(1, M) * sum(d[m][i] / (l[m][i] ** 2) for i in range(K) for m in range(M))

    # Desired signal: |E[h_k^H C_k h_hat_k]|^2 = (N * sum_m c_{mk} * sigma_{mk}^2)^2 = (M*N)^2
    ds_sq = Fraction((M * N) ** 2)

    # Beamforming uncertainty variance: Var(h_k^H C_k h_hat_k)
    # Using exact complex Gaussian 4th-moment identity for jointly circular Gaussian vectors:
    # Var(sum_{m,n} conj(h_{mkn}) c_{mk} h_hat_{mkn}) = N * sum_m c_{mk}^2 * l_{mk} * sigma_{mk}^2
    # = N * sum_m (d_{mk}/l_{mk}^2)^2 * l_{mk} * (l_{mk}^2/d_{mk}) = N * sum_m d_{mk} / l_{mk}
    bu_var = N * sum(d[m][k] / l[m][k] for m in range(M))

    # Multi-user interference for i != k:
    # E[|h_k^H C_i h_hat_i|^2] = |E[h_k^H C_i h_hat_i]|^2 + Var(h_k^H C_i h_hat_i)
    # where E[h_{mkn}^* h_hat_{min}] = kappa_{mi} * l_{mk} * (psi_k^H psi_i) -> Wait:
    # h_hat_{mi} = kappa_{mi} (sum_j h_{mj} (psi_j^H psi_i) + noise),
    # so E[h_{mkn}^* h_hat_{min}] = kappa_{mi} * l_{mk} * (psi_k^H psi_i),
    # hence c_{mi} * E[h_{mkn}^* h_hat_{min}] = (l_{mk} / l_{mi}) * (psi_k^H psi_i).
    # Summing over m, n: |E|^2 = N^2 * |psi_k^H psi_i|^2 * (sum_m l_{mk} / l_{mi})^2.
    # And Var = N * sum_m c_{mi}^2 * l_{mk} * sigma_{mi}^2 = N * sum_m (d_{mi}/l_{mi}^2) * l_{mk}.
    mui = Fraction(0)
    for i in range(K):
        if i == k:
            continue
        coh = (N ** 2) * psi_inner_sq[k][i] * (sum(l[m][k] / l[m][i] for m in range(M)) ** 2)
        incoh = N * sum((d[m][i] / (l[m][i] ** 2)) * l[m][k] for m in range(M))
        mui += coh + incoh

    noise = inv_mu / P
    return ds_sq / (bu_var + mui + noise)


def de_sinr_lemma3(M, K, N, tau_tr, l, psi_inner_sq, rho_tr, P, k):
    """Exact Lemma 3 Eq. (15) / Eq. (29) formula (bare_jrnl.tex L974, L1565)."""
    d = lmmse_denom(l, psi_inner_sq, rho_tr, tau_tr, M, K)
    aleph = Fraction(M * N)
    denom = Fraction(1, M) * sum(
        (d[m][i] / (l[m][i] ** 2)) * (l[m][k] + aleph / P)
        for i in range(K)
        for m in range(M)
    ) - 1
    return aleph / denom


def verify_lemma3_three_regimes():
    # Regime 1: Pilot contamination (M=1, K=2, tau_tr=1, alpha=3, rho_tr=1, P=1)
    l_pc = [[comm_path_loss_alpha3(1), comm_path_loss_alpha3(2)]]
    assert l_pc == [[Fraction(1), Fraction(1, 8)]]
    psi_pc = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]
    for N in range(1, 25):
        u = uatf_sinr_exact(1, 2, N, 1, l_pc, psi_pc, Fraction(1), Fraction(1), 0)
        de = de_sinr_lemma3(1, 2, N, 1, l_pc, psi_pc, Fraction(1), Fraction(1), 0)
        assert u == Fraction(N ** 2) / (64 * (N ** 2) + Fraction(1105, 8) * N + Fraction(1105, 8))
        assert de == Fraction(N) / (Fraction(1105, 8) * N + Fraction(1097, 8))
    # Limits as N -> inf: 1/64 vs 8/1105
    assert Fraction(1, 64) != Fraction(8, 1105)
    assert Fraction(1, 64) - Fraction(8, 1105) == Fraction(593, 70720)

    # Regime 2: Single user (M=1, K=1, tau_tr=1, alpha=3, rho_tr=1, P=1)
    l_su = [[comm_path_loss_alpha3(1)]]
    psi_su = [[Fraction(1)]]
    for N in range(1, 30):
        u = uatf_sinr_exact(1, 1, N, 1, l_su, psi_su, Fraction(1), Fraction(1), 0)
        de = de_sinr_lemma3(1, 1, N, 1, l_su, psi_su, Fraction(1), Fraction(1), 0)
        assert u == Fraction(N ** 2, 2 * N + 2)
        assert de == Fraction(N, 2 * N + 1) <= Fraction(1)
        if N >= 8:
            assert u >= Fraction(2) and u - de >= Fraction(1)

    # Regime 3: Orthogonal pilots (M=1, K=2, tau_tr=2, alpha=3, rho_tr=1, P=1)
    psi_orth = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    for N in [1, 2, 10, 100, 150]:
        u = uatf_sinr_exact(1, 2, N, 2, l_pc, psi_orth, Fraction(1), Fraction(1), 0)
        de = de_sinr_lemma3(1, 2, N, 2, l_pc, psi_orth, Fraction(1), Fraction(1), 0)
        assert u == Fraction(N ** 2) / (Fraction(83, 2) * N + Fraction(83, 2))
        assert de <= Fraction(1)
        if N >= 100:
            assert u >= Fraction(2) and u - de >= Fraction(1)


def exp_taylor_bounds(x_frac, terms=40):
    """For x > 0, return exact rational (lb, ub) for e^x."""
    assert x_frac > 0
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        s += term
        term = term * x_frac / (k + 1)
    # Remainder <= term / (1 - x/(terms+1)) when terms+1 > x
    assert terms + 1 > x_frac
    rem_ub = term / (1 - x_frac / (terms + 1))
    return s, s + rem_ub


def verify_theorem2_and_alzer():
    # Theorem 2 (bare_jrnl.tex L1006-1016):
    # lam=20, beta=1/2, lam_c=10, lam_u=1, tau_tr=10, alpha=3, rho_tr=10, P=10, N_tilde=3, gamma_th=1
    lam_c = Fraction(10)
    lam_u = Fraction(1)
    tau_tr = Fraction(10)
    alpha = Fraction(3)
    rho_tr = Fraction(10)
    P = Fraction(10)
    N_tilde = 3

    # Using pi > 3 (exact): psi(3) < (1/100) * (1 + 1/90) * (1 + 6/10) - 1 < -1/2
    psi_ub = (lam_u / (lam_c * tau_tr)) * (lam_u + (alpha - 2) / (alpha * 3 * rho_tr)) * (
        1 + (alpha - 1) * N_tilde / ((alpha - 2) * P)
    ) - 1
    assert psi_ub == Fraction(1, 100) * Fraction(91, 90) * Fraction(8, 5) - 1
    assert psi_ub < Fraction(-1, 2)

    # eta_c = 3 * (3!)^(-1/3) = 3 * 6^(-1/3). Since 6 < 8 = 2^3, 6^(1/3) < 2, so eta_c > 3/2.
    assert 6 < 2 ** 3
    eta_c_lb = Fraction(3, 2)
    neg_arg_lb = eta_c_lb * 1 * (-psi_ub)
    assert neg_arg_lb > Fraction(3, 4)
    # Since arg = eta_c * gamma_th * (-psi) > 3/4 > 0, exp(arg) > 1,
    # hence 1 - exp(arg) < 0, and since N_tilde = 3 is odd, (1 - exp(arg))^3 < 0,
    # so claimed lower bound 1 - (1 - exp(arg))^3 > 1!
    e_lb, _ = exp_taylor_bounds(neg_arg_lb, terms=20)
    assert e_lb > Fraction(1)
    assert 1 - (1 - e_lb) ** N_tilde > Fraction(1)

    # Verify Alzer's 1997 inequality direction at n=2, x=1 (with alzerScale(2) = (2!)^{-1/2} = 1/sqrt(2)):
    # regularizedUpperGamma(2, 1) = 2 * e^{-1} vs Alzer upper bound 1 - (1 - e^{-1/sqrt(2)})^2.
    e1_lb, _ = exp_taylor_bounds(Fraction(1), terms=15)
    ccdf_ub = Fraction(2) / e1_lb  # exact rational upper bound on 2/e

    # 1/sqrt(2) < 5/7 (since 1/2 < 25/49) => e^{-1/sqrt(2)} > e^{-5/7} = 1 / e^{5/7},
    # => 1 - (1 - e^{-1/sqrt(2)})^2 > 1 - (1 - 1/e^{5/7})^2.
    assert Fraction(1, 2) < Fraction(5, 7) ** 2
    _, e_s2inv_ub = exp_taylor_bounds(Fraction(5, 7), terms=15)
    alzer_lb = 1 - (1 - Fraction(1) / e_s2inv_ub) ** 2
    assert ccdf_ub < alzer_lb, "Gamma CCDF(2,1) is strictly BELOW Alzer's upper bound"


if __name__ == "__main__":
    verify_lemma3_three_regimes()
    verify_theorem2_and_alzer()
    print("ALL_CHECKS_PASSED_2604_06657")
