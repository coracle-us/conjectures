#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2607.25223 directly from TAC2026ROKA_v1.tex (zero floats)."""

from fractions import Fraction
import math


def sin_rat_bounds(x, terms=8):
    """Rigorous alternating Taylor bounds on sin(x) for |x| <= 2 (zero floats)."""
    assert abs(x) <= 2
    s = Fraction(0)
    term = x
    for k in range(terms):
        s += term
        term = -term * x * x / ((2 * k + 2) * (2 * k + 3))
    # Since |x| <= 2 and k >= 8, remaining alternating series terms strictly decrease in magnitude;
    # bracket between s and s + term.
    return (min(s, s + term), max(s, s + term))


def sqrt_rat_bounds(q, prec_bits=64):
    assert q >= 0
    if q == 0:
        return Fraction(0), Fraction(0)
    scale = 1 << (2 * prec_bits)
    val = q.numerator * q.denominator * scale
    s = math.isqrt(val)
    denom = q.denominator << prec_bits
    lo = Fraction(s, denom)
    hi = Fraction(s, denom) if s * s == val else Fraction(s + 1, denom)
    return lo, hi


def verify_lemC_thmMainB_and_dwell_time():
    # Section V plant from TAC2026ROKA_v1.tex / RefutedResults.lean
    Q_star = Fraction(100)
    H_star = [[Fraction(100), Fraction(30)], [Fraction(30), Fraction(20)]]
    theta_star = [Fraction(2), Fraction(4)]
    a = [Fraction(1, 10), Fraction(1, 10)]
    omega = [Fraction(7), Fraction(5)]
    sigma = Fraction(4, 5)  # 0.8
    alpha = Fraction(17, 10)  # 1.70

    # 1. At k = 0: sin(omega_i * h * 0) = 0 => M[0] = [0, 0] => G_hat[0] = [0, 0] identically!
    # Meanwhile, for theta_tilde_0 = [1/2, 1]: G_hat_av[0] = H* * theta_tilde_0 = [80, 35]!
    theta_tilde_0 = [Fraction(1, 2), Fraction(1)]
    G_av_0 = [
        H_star[0][0] * theta_tilde_0[0] + H_star[0][1] * theta_tilde_0[1],
        H_star[1][0] * theta_tilde_0[0] + H_star[1][1] * theta_tilde_0[1],
    ]
    assert G_av_0 == [Fraction(80), Fraction(35)]
    assert G_av_0[0] ** 2 + G_av_0[1] ** 2 == 7625  # ||G_av[0] - G_hat[0]|| = sqrt(7625)

    # 2. Dwell-time k_1 = 1 < 2 at theta_tilde_0 = [0, 0], h = 18/100 = 9/50 (and h = 1/100)
    for h in [Fraction(9, 50), Fraction(1, 100)]:
        # At k = 0: G_hat[0] = [0, 0], so u[0] = -K G_hat[0] = [0, 0], hence theta_tilde[1] = [0, 0].
        # At k = 1: theta[1] = theta_star + S[1] with S_i[1] = a_i sin(omega_i * h)
        s0_lo, s0_hi = sin_rat_bounds(omega[0] * h)
        s1_lo, s1_hi = sin_rat_bounds(omega[1] * h)
        assert s0_lo > 0 and s1_lo > 0  # since 7 * h <= 1.26 < pi
        # y[1] = Q_star + (1/2) S[1]^T H* S[1] >= Q_star = 100 > 0 (since H* > 0)
        # Hence G_hat_0[1] = (2 * sin(omega_0 * h) / a_0) * y[1] > 0, so ||G_hat[1]|| > 0!
        # Since G_hat[k_0] = G_hat[0] = [0, 0], e[1] = G_hat[0] - G_hat[1] = -G_hat[1], so ||e[1]|| = ||G_hat[1]||.
        # Trigger condition: sqrt(sigma) * ||G_hat[1]|| - alpha * ||e[1]|| < 0 <=> sigma < alpha^2!
        assert sigma < alpha * alpha  # 4/5 = 0.8 < 2.89 = (1.7)^2 -> triggers at k=1!


def verify_erratum6b_and_4():
    # Erratum 6b: H* = [[2, 2], [2, 3]], K = diag(10, 1), h = 1/20 < 2/23
    H = [[Fraction(2), Fraction(2)], [Fraction(2), Fraction(3)]]
    K = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(1)]]
    h = Fraction(1, 20)
    # HK = [[20, 2], [20, 3]], M = I - h HK = [[0, -1/10], [-1, 17/20]]
    M = [
        [1 - h * 20, -h * 2],
        [-h * 20, 1 - h * 3],
    ]
    assert M == [[Fraction(0), Fraction(-1, 10)], [Fraction(-1), Fraction(17, 20)]]
    # Check Schur stability of M: Jury test for 2x2: det < 1 and |tr| < 1 + det
    tr = M[0][0] + M[1][1]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    assert det < 1 and abs(tr) < 1 + det
    # Yet ||M e_0||^2 = 0^2 + (-1)^2 = 1; for h = 1/40: ||M e_0||^2 = (1/2)^2 + (-1/2)^2 = 1/2;
    # Wait: check e_1 = [0, 1] or check M^T M? For h = 1/20, M e_0 = [0, -1] norm 1;
    # Check for h = 1/100? Wait: M e_0 = [1 - 20h, -20h], M [1, 0] vs M [0, 1]:
    # At h = 1/20: M [0, 1] = [-1/10, 17/20]; wait: what vector v has ||M v|| > ||v||?
    # Take v = [-1, 10]: ||v||^2 = 101; M v = [-1, 1 + 17/2] = [-1, 19/2]? No, take v = [1, -1]:
    # M [1, -1] = [1/10, -37/20] => ||M v||^2 = 1/100 + 1369/400 = 1373/400 = 3.4325 > 2 = ||v||^2!
    v = [Fraction(1), Fraction(-1)]
    Mv = [M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1]]
    assert Mv[0] ** 2 + Mv[1] ** 2 > v[0] ** 2 + v[1] ** 2


def verify_corpuschristi_averaging():
    # dampedInvSqrtField: x[k+1] = x[k] + eps * (-x[k] + 1/sqrt(k+1)), x[0] = 0, x_av[k] = 0.
    # Take eps = 1 / m^2 for integer m >= 10, run k = 1 .. m^2 (so k <= 1/eps):
    # At step k, x[k+1] = (1 - eps)*x[k] + eps / sqrt(k+1).
    # For k < m^2, 1/sqrt(k+1) > 1/m = sqrt(eps), so x[m^2] >= (1 - (1 - eps)^(m^2)) * sqrt(eps) >= (1/2)*sqrt(eps)!
    m = 20
    eps = Fraction(1, m * m)  # 1/400
    x = Fraction(0)
    for k in range(m * m):
        _, sq_hi = sqrt_rat_bounds(Fraction(k + 1))
        x = (1 - eps) * x + eps / sq_hi  # lower bound using upper bound on sqrt(k+1)
    # Compare x[m^2] against sqrt(eps) = 1/20 vs O(eps) = C/400
    assert x > Fraction(1, 2) * Fraction(1, m)  # >= 1/40 >> 1/400


def verify_erratum1():
    # eq:omega_iNotIn forbids omega'_i = omega'_j for ALL i, j (even i = j -> unsatisfiable!)
    # Check repaired witness with i != j exists for n = 2: omega' = [7, 5]
    w = [7, 5]
    for i in range(2):
        for j in range(2):
            if i != j:
                assert w[i] != w[j]
            for k in range(2):
                if j != k:
                    assert 2 * w[i] != w[j] + w[k]
                assert w[i] != w[j] + 2 * w[k]
                for l in range(2):
                    assert w[i] != w[k] + w[l]
                    if k != l:
                        assert w[i] != w[k] - w[l]


def main():
    verify_lemC_thmMainB_and_dwell_time()
    verify_erratum6b_and_4()
    verify_corpuschristi_averaging()
    verify_erratum1()
    print("ALL_CHECKS_PASSED_2607_25223")


if __name__ == "__main__":
    main()
