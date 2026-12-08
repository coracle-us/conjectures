#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2604.25467 directly from method.tex & theory.tex (zero floats)."""

from fractions import Fraction
import math


def sqrt_rat_bounds(q, prec_bits=200):
    """
    Return exact rational interval (lo, hi) such that lo <= sqrt(q) <= hi,
    using integer math.isqrt at 2*prec_bits scaling. Zero floats!
    """
    assert q >= 0
    if q == 0:
        return Fraction(0), Fraction(0)
    num, den = q.numerator, q.denominator
    scale = 1 << (2 * prec_bits)
    # sqrt(num / den) = sqrt(num * den * scale) / (den * 2^prec_bits)
    val = num * den * scale
    s = math.isqrt(val)
    denom = den << prec_bits
    lo = Fraction(s, denom)
    hi = Fraction(s, denom) if s * s == val else Fraction(s + 1, denom)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def _round_down(q, sig_bits=256):
    if q == 0:
        return Fraction(0)
    num, den = q.numerator, q.denominator
    e = num.bit_length() - den.bit_length() - sig_bits
    if e >= 0:
        d = den << e
        m = num // d  # Python floor division
        return Fraction(m << e, 1)
    else:
        k = -e
        m = (num << k) // den
        return Fraction(m, 1 << k)


def _round_up(q, sig_bits=256):
    return -_round_down(-q, sig_bits)


def iv_round(iv, sig_bits=256):
    lo, hi = iv
    rlo = _round_down(lo, sig_bits)
    rhi = _round_up(hi, sig_bits)
    assert rlo <= lo and hi <= rhi
    return (rlo, rhi)


def iv_add(a, b):
    return iv_round((a[0] + b[0], a[1] + b[1]))


def iv_sub(a, b):
    return iv_round((a[0] - b[1], a[1] - b[0]))


def iv_mul(a, b):
    prods = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return iv_round((min(prods), max(prods)))


def iv_div_pos(a, b):
    assert b[0] > 0
    return iv_mul(a, iv_round((Fraction(1) / b[1], Fraction(1) / b[0])))


def iv_min(a, b):
    return (min(a[0], b[0]), min(a[1], b[1]))


def iv_sq(a):
    if a[0] >= 0:
        return iv_round((a[0] * a[0], a[1] * a[1]))
    if a[1] <= 0:
        return iv_round((a[1] * a[1], a[0] * a[0]))
    return iv_round((Fraction(0), max(a[0] * a[0], a[1] * a[1])))


def mat3_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat3_iv_mul(A, B):
    res = [[(Fraction(0), Fraction(0)) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = (Fraction(0), Fraction(0))
            for k in range(3):
                s = iv_add(s, iv_mul(A[i][k], B[k][j]))
            res[i][j] = s
    return res


def mat3_iv_T(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def main():
    # Counterexample parameters from Refutation.lean
    d, r, N, K, T = 2, 1, 2, 2, 1200
    rho = Fraction(r, d)  # 1/2
    L = Fraction(1, 1 << 6000)
    B = Fraction(1 << 2500)
    sigma = Fraction(1)
    FStar = Fraction(0)

    # Initial state: x0 = (2/L, 0), c0 = (0,0), c1 = (0,0), c = (0,0)
    x0_coord0 = Fraction(2) / L
    # F_0(x) = (L/2)||x||^2 + B x_0, F_1(x) = -B x_0 => F(x) = (L/4)||x||^2
    # grad F_0(x) = (L x_0 + B, L x_1), grad F_1(x) = (-B, 0), grad F(x) = (L/2 x_0, L/2 x_1)
    # Check globalGrad at x0: ||grad F(x0)||^2 = ((L/2)*(2/L))^2 = 1
    assert (L / 2 * x0_coord0) ** 2 == 1
    Delta_F = (L / 4) * (x0_coord0 ** 2) - FStar
    assert Delta_F == Fraction(1) / L  # 2^6000
    C0 = Fraction(1, 2) * ((L * x0_coord0 + B) ** 2 + (-B) ** 2)
    assert C0 == Fraction(1, 2) * ((2 + B) ** 2 + B ** 2)

    # Stepsize formulas from Corollary 1 (theory.tex L1315-1330):
    CStar = Fraction(100)
    eta_l_1 = Fraction(1) / (2 * K * L)
    eta_l_2 = sqrt_rat_bounds(rho / (864 * (L ** 2) * (K ** 3)))
    eta_l_3 = sqrt_rat_bounds((Delta_F + C0) / (CStar * L * K * (sigma ** 2) * T * rho))
    eta_l = iv_min((eta_l_1, eta_l_1), iv_min(eta_l_2, eta_l_3))

    eta_0 = min(Fraction(1) / (4 * L), rho / (2 * L))
    assert eta_0 == Fraction(1) / (4 * L)
    eta_1 = sqrt_rat_bounds(2 * N * K * (Delta_F + C0) / (L * (sigma ** 2) * T))
    # eta_tilde = (eta_0^{-1} + eta_1^{-1})^{-1}
    inv_sum = iv_add((Fraction(1) / eta_0, Fraction(1) / eta_0), iv_div_pos((Fraction(1), Fraction(1)), eta_1))
    eta_tilde = iv_div_pos((Fraction(1), Fraction(1)), inv_sum)
    eta_g = iv_div_pos(eta_tilde, iv_mul(eta_l, (Fraction(K), Fraction(K))))

    # Check Theorem 1 stepsize hypotheses (theory.tex L1024-1028):
    assert eta_l[1] <= Fraction(1) / (2 * K * L)
    assert eta_tilde[1] <= Fraction(1) / (4 * L)
    assert 72 * (K ** 3) * (L ** 2) * iv_sq(eta_l)[1] <= rho / 8
    assert 3456 * (L ** 4) * iv_sq(eta_tilde)[1] * (K ** 3) * iv_sq(eta_l)[1] / (rho ** 3) <= 1
    assert 4 * (L ** 2) * iv_sq(eta_tilde)[1] / (rho ** 2) <= 1

    # Check Corollary 1 RHS < 1:
    # 112 * L / rho^2 * (Delta_F + C0) / T + 8 * sqrt(2) / rho * sigma / sqrt(N*K*T) * sqrt(L*(Delta_F + C0))
    sqrt2 = sqrt_rat_bounds(Fraction(2))
    sqrt_NKT = sqrt_rat_bounds(Fraction(N * K * T))
    sqrt_L_DC = sqrt_rat_bounds(L * (Delta_F + C0))
    rhs_cor = iv_add(
        (112 * L / (rho ** 2) * (Delta_F + C0) / T, 112 * L / (rho ** 2) * (Delta_F + C0) / T),
        iv_mul(
            iv_div_pos(iv_mul((Fraction(8), Fraction(8)), sqrt2), (rho, rho)),
            iv_div_pos(sqrt_L_DC, sqrt_NKT),
        ),
    )
    assert rhs_cor[1] < 1, f"Cor RHS not < 1: {rhs_cor[1]}"

    # Check Theorem 1 RHS < 1:
    # 8*(Delta_F + C0)/(rho * eta_tilde * T) + 4*L*sigma^2*eta_tilde/(rho*N*K) + 8000*L^2*K*eta_l^2*sigma^2/rho
    term1 = iv_div_pos(
        (8 * (Delta_F + C0), 8 * (Delta_F + C0)),
        iv_mul((rho * T, rho * T), eta_tilde),
    )
    term2 = iv_mul((4 * L * (sigma ** 2) / (rho * N * K), 4 * L * (sigma ** 2) / (rho * N * K)), eta_tilde)
    term3 = iv_mul((8000 * (L ** 2) * K * (sigma ** 2) / rho, 8000 * (L ** 2) * K * (sigma ** 2) / rho), iv_sq(eta_l))
    rhs_thm = iv_add(term1, iv_add(term2, term3))
    assert rhs_thm[1] < 1, f"Thm RHS not < 1: {rhs_thm[1]}"

    # Check Lemma 3 mixed term at round 0 (refute_lemma3_mixed_term_zero):
    # At x = x0, cClient = 0, cGlob = 0, P = [1,0] w.p. 1/2 and [0,1] w.p. 1/2.
    # For P = [0,1]: noise is along e0, so P * noise = 0!
    # For P = [1,0] (prob 1/2): K=2 steps for client 0 and client 1:
    # avgLocalFullGrad = (1/4) sum_{i=0,1} sum_{k=0,1} gradFi(y_{i}^{0,k})
    # avgLocalNoise = (1/4) sum_{i=0,1} sum_{k=0,1} xi_{i}^{0,k} e0
    # Client 1 has constant gradF1, so inner product with noise is 0.
    # Client 0: gradF0(y_0^{0,0}) independent of xi; gradF0(y_0^{0,1}) = gradF0(x0) - L * eta_l * (gradF0(x0) + xi_{0,0}) e0.
    # Only correlation is between -L * eta_l * xi_{0,0} / 4 (in avgLocalFullGrad) and xi_{0,0} / 4 (in avgLocalNoise):
    # E[inner] = (1/2 for P=[1,0]) * (-L * eta_l / 16) * E[xi_{0,0}^2] = -L * eta_l / 32 < 0!
    mixed_term = iv_mul((-(L / 32), -(L / 32)), eta_l)
    assert mixed_term[1] < 0

    # Exact Algorithm 1 moment recurrence on v_t = (x_0^t, c_{0,0}^t, c_{1,0}^t)^T (coord 1 stays 0):
    # Note c^t = (c_0^t + c_1^t)/2 always.
    # When P_t = [0, 1] (prob 1/2): v_{t+1} = v_t (since coord 1 is 0 and noise is along e0!).
    # When P_t = [1, 0] (prob 1/2):
    #   Client 0 (K=2):
    #     y0_0 = x, g0_0 = L*x + B + xi00
    #     y0_1 = x - eta_l*(g0_0 - c0 + (c0+c1)/2) = x - eta_l*(L*x + B + xi00 - (c0-c1)/2)
    #     g0_1 = L*y0_1 + B + xi01
    #     c0_{t+1} = (g0_0 + g0_1)/2
    #   Client 1 (K=2):
    #     g1_0 = -B + xi10, g1_1 = -B + xi11
    #     c1_{t+1} = (g1_0 + g1_1)/2 = -B + (xi10 + xi11)/2
    #   x_{t+1} = x - eta_g * (eta_l * K / 2) * ((g0_0 + g0_1)/2 + (g1_0 + g1_1)/2 - 0)
    #           = x - (eta_tilde / 4) * (g0_0 + g0_1 + g1_0 + g1_1)
    #   Note: in x_{t+1}, c0 - c1 enters via y0_1, and c = (c0+c1)/2 cancels in sum of client updates!
    # Let's represent v_{t+1} = A * v_t + b + noise_vec (when P_t = [1,0]).
    # Expressing each scalar as exact interval:
    # g0_0_det = L*x + B
    # g0_1_det = L*(1 - L*eta_l)*x + L*(1 - L*eta_l)*0 + (B - L*eta_l*B) + L*eta_l/2 * c0 - L*eta_l/2 * c1
    # Wait: let's write 3x3 matrix A_p0 and 3-vector b_p0 carefully!
    L_eta = iv_mul((L, L), eta_l)
    one = (Fraction(1), Fraction(1))
    zero = (Fraction(0), Fraction(0))
    half_L_eta = iv_mul((Fraction(1, 2), Fraction(1, 2)), L_eta)
    one_m_Leta = iv_sub(one, L_eta)
    two_m_Leta = iv_sub((Fraction(2), Fraction(2)), L_eta)  # g0_0 + g0_1 coeff on B and L*x

    # g0_0 + g0_1 (deterministic part):
    # = L*(2 - L*eta_l)*x + (L*eta_l/2)*c0 - (L*eta_l/2)*c1 + (2 - L*eta_l)*B
    g0_sum_x = iv_mul((L, L), two_m_Leta)
    g0_sum_c0 = half_L_eta
    g0_sum_c1 = (-half_L_eta[1], -half_L_eta[0])
    g0_sum_b = iv_mul((B, B), two_m_Leta)

    # g1_0 + g1_1 (deterministic part) = -2*B
    # Total sum g0_0 + g0_1 + g1_0 + g1_1 (deterministic part):
    # = g0_sum_x * x + g0_sum_c0 * c0 + g0_sum_c1 * c1 - L*eta_l * B
    tot_b = iv_mul((-(B), -(B)), L_eta)
    et4 = iv_mul((Fraction(1, 4), Fraction(1, 4)), eta_tilde)

    A_p0 = [
        [
            iv_sub(one, iv_mul(et4, g0_sum_x)),
            iv_mul((-et4[1], -et4[0]), g0_sum_c0),
            iv_mul((-et4[1], -et4[0]), g0_sum_c1),
        ],
        [
            iv_mul((Fraction(1, 2), Fraction(1, 2)), g0_sum_x),
            iv_mul((Fraction(1, 2), Fraction(1, 2)), g0_sum_c0),
            iv_mul((Fraction(1, 2), Fraction(1, 2)), g0_sum_c1),
        ],
        [zero, zero, zero],
    ]
    b_p0 = [
        iv_mul((-et4[1], -et4[0]), tot_b),
        iv_mul((Fraction(1, 2), Fraction(1, 2)), g0_sum_b),
        (-B, -B),
    ]
    # Noise terms when P_t = [1, 0]:
    # g0_0 + g0_1 noise = (1 - L*eta_l)*xi00 + xi01
    # g1_0 + g1_1 noise = xi10 + xi11
    # Since xi00, xi01, xi10, xi11 are iid +-1 (var=1):
    #   For x: coeff is -et4 * [(1-L*eta_l), 1, 1, 1]
    #   For c0: coeff is (1/2) * [(1-L*eta_l), 1, 0, 0]
    #   For c1: coeff is (1/2) * [0, 0, 1, 1]
    # Covariance Sigma_p0 = E[w w^T]:
    w_x = [iv_mul((-et4[1], -et4[0]), one_m_Leta), (-et4[1], -et4[0]), (-et4[1], -et4[0]), (-et4[1], -et4[0])]
    w_c0 = [iv_mul((Fraction(1, 2), Fraction(1, 2)), one_m_Leta), (Fraction(1, 2), Fraction(1, 2)), zero, zero]
    w_c1 = [zero, zero, (Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2))]
    ws = [w_x, w_c0, w_c1]
    Sigma_p0 = [[zero for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = zero
            for m in range(4):
                s = iv_add(s, iv_mul(ws[i][m], ws[j][m]))
            Sigma_p0[i][j] = s

    # Maintain exact interval bounds on mu = E[v_t] and M2 = E[v_t v_t^T]
    mu = [(x0_coord0, x0_coord0), zero, zero]
    M2 = [[zero for _ in range(3)] for _ in range(3)]
    M2[0][0] = (x0_coord0 * x0_coord0, x0_coord0 * x0_coord0)

    half = (Fraction(1, 2), Fraction(1, 2))
    grad_coeff = (L * L / 4, L * L / 4)
    min_grad_sq_lb = iv_mul(grad_coeff, M2[0][0])[0]

    for t in range(1, T):
        # Update mu_next = (1/2)*mu + (1/2)*(A_p0 * mu + b_p0)
        A_mu = [zero, zero, zero]
        for i in range(3):
            s = b_p0[i]
            for j in range(3):
                s = iv_add(s, iv_mul(A_p0[i][j], mu[j]))
            A_mu[i] = s
        mu_next = [iv_mul(half, iv_add(mu[i], A_mu[i])) for i in range(3)]

        # Update M2_next = (1/2)*M2 + (1/2)*(A_p0 M2 A_p0^T + A_p0 mu b^T + b mu^T A_p0^T + b b^T + Sigma_p0)
        A_M2_AT = mat3_iv_mul(mat3_iv_mul(A_p0, M2), mat3_iv_T(A_p0))
        A_mu_only = [iv_sub(A_mu[i], b_p0[i]) for i in range(3)]
        M2_p0 = [[zero for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                cross1 = iv_mul(A_mu_only[i], b_p0[j])
                cross2 = iv_mul(b_p0[i], A_mu_only[j])
                bb = iv_mul(b_p0[i], b_p0[j])
                M2_p0[i][j] = iv_add(A_M2_AT[i][j], iv_add(cross1, iv_add(cross2, iv_add(bb, Sigma_p0[i][j]))))
        M2_next = [[iv_mul(half, iv_add(M2[i][j], M2_p0[i][j])) for j in range(3)] for i in range(3)]

        mu, M2 = mu_next, M2_next
        g_sq_lb = iv_mul(grad_coeff, M2[0][0])[0]
        if g_sq_lb < min_grad_sq_lb:
            min_grad_sq_lb = g_sq_lb

    assert min_grad_sq_lb >= 1, f"min E[||grad F||^2] lower bound < 1: {min_grad_sq_lb}"
    print(f"ALL_CHECKS_PASSED_2604_25467 (min E[||grad F||^2] >= {min_grad_sq_lb.numerator // min_grad_sq_lb.denominator})")


if __name__ == "__main__":
    main()
