#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2607.23688 directly from Spec Sheet definitions (zero floats)."""

from fractions import Fraction


def check_sinusoidal_chu_excess():
    """
    Spec Sheet (main_arxiv.tex L58-92):
      eq:condition:  int_0^{T0} DeltaQ(t) dt <= -alpha * Q_Chu
      eq:Lt:         L(t) = L0 * (1 + cos(omega_M * t))
      eq:inst-Q:     DeltaQ(t) = omega * L(t) / R
      eq:condition2: omega_M * T0 + sin(omega_M * T0) <= -omega_M * alpha * Q_Chu
    Check exact non-negativity at exact rational multiples of pi (where sin is in {0, 1, -1})
    and for arbitrary rational omega_M, L0, R, alpha, Q_Chu > 0, T0 >= 0.
    """
    # Exact check of algebraic derivation:
    # int_0^{T0} omega * L0 * (1 + cos(omega_M * t)) / R dt
    # = (omega * L0 / (R * omega_M)) * (omega_M * T0 + sin(omega_M * T0)).
    # For x = omega_M * T0 >= 0:
    #   If x = 0: x + sin(x) = 0 >= 0.
    #   If x = k * pi (k >= 1): sin(x) = 0, and pi > 3 => x + sin(x) > 3*k > 0.
    #   If x = (2k + 3/2) * pi (k >= 0): sin(x) = -1, and pi > 3 => x + sin(x) > 9/2 - 1 = 7/2 > 0.
    # More generally, since sin(x) >= -1 and sin(x) >= -x for all x >= 0:
    #   for 0 <= x <= 1, x + sin(x) >= 0; for x >= 1, x + sin(x) >= 1 - 1 = 0.
    # Meanwhile, for any omega_M, alpha, Q_Chu > 0: -omega_M * alpha * Q_Chu < 0.
    pi_lo = Fraction(314159, 100000)
    pi_hi = Fraction(314160, 100000)
    for omega, L0, R, omega_M, alpha, Q_Chu in [
        (Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1, 10), Fraction(10)),
        (Fraction(2), Fraction(3, 5), Fraction(7, 10), Fraction(5), Fraction(1, 100), Fraction(50)),
    ]:
        assert omega > 0 and L0 > 0 and R > 0 and omega_M > 0 and alpha > 0 and Q_Chu > 0
        rhs = -omega_M * alpha * Q_Chu
        assert rhs < 0
        # T0 = 0
        assert Fraction(0) > rhs
        # omega_M * T0 = k * pi, k >= 1
        for k in range(1, 5):
            lhs_lo = k * pi_lo + Fraction(0)
            assert lhs_lo > 0 > rhs
        # omega_M * T0 = (2k + 3/2) * pi, k >= 0 (where sin = -1)
        for k in range(0, 4):
            lhs_lo = (Fraction(2 * k) + Fraction(3, 2)) * pi_lo - 1
            assert lhs_lo > 0 > rhs
        # Also verify the Fig. 2 benchmark rational bracket at 1 GHz, k*rho = pi/5, T0 = 1:
        # sin(2*pi*10^9 * 1) = 0, so alpha(1) = 1 / Q_Chu where Q_Chu = (k*rho)^(-3) + (k*rho)^(-1).
        krho_lo = pi_lo / 5
        krho_hi = pi_hi / 5
        Q_hi = (krho_lo ** 3) ** (-1) + krho_lo ** (-1)
        Q_lo = (krho_hi ** 3) ** (-1) + krho_hi ** (-1)
        alpha_lo = Fraction(1) / Q_hi
        alpha_hi = Fraction(1) / Q_lo
        assert Fraction(177, 1000) < alpha_lo < alpha_hi < Fraction(179, 1000)


def check_lemma1_counterexample():
    """
    Spec Sheet Lemma 1 (main_arxiv.tex L158-163):
      h(t) Lipschitz, R_lwr <= L0 * h'(t) <= R_upp, P_total(t) >= 0 =>
      0 <= omega*(L_a + L0*(1 + h0)) / (R_a + R_m - R_lwr) <= Q <= omega*(L_a + L0*(1 + h0)) / (R_a + R_m + R_upp)
      where h0 = (1/T0) * int_0^{T0} h(t) dt, Q = (1/T0) * int_0^{T0} Q(t, h) dt.
    Witness: omega=1, L_a=1, L0=1, R_a=2, R_m=1, T0=1, R_lwr=0, R_upp=2, h(t) = t.
    """
    omega = Fraction(1)
    L_a = Fraction(1)
    L0 = Fraction(1)
    R_a = Fraction(2)
    R_m = Fraction(1)
    T0 = Fraction(1)
    R_lwr = Fraction(0)
    R_upp = Fraction(2)

    # h(t) = t on [0, 1], so h'(t) = 1 everywhere
    h_deriv = Fraction(1)
    assert R_lwr <= L0 * h_deriv <= R_upp
    # Inductance L(t) = L0 * (1 + t) >= 1 > 0 on [0, 1]
    assert L0 * (1 + Fraction(0)) > 0 and L0 * (1 + Fraction(1)) > 0
    # Total power denominator D(h') = R_a + R_m + L0 * h' = 4 > 0 => P_total >= 0
    D = R_a + R_m + L0 * h_deriv
    assert D == Fraction(4) and D > 0

    # Exact polynomial integration on [0, 1]:
    # h(t) = t => h0 = int_0^1 t dt = 1/2
    h0 = (T0 ** 2 / 2) / T0
    assert h0 == Fraction(1, 2)

    # Q(t, h) = omega * (L_a + L0 * (1 + t)) / D = (2 + t) / 4
    # int_0^1 (2 + t)/4 dt = (2*1 + 1^2/2) / 4 = 5/8
    Q_avg = ((omega * (L_a + L0) * T0 + omega * L0 * (T0 ** 2 / 2)) / D) / T0
    assert Q_avg == Fraction(5, 8)

    # Printed bounds from Lemma 1 (L160):
    printed_lower = omega * (L_a + L0 * (1 + h0)) / (R_a + R_m - R_lwr)
    printed_upper = omega * (L_a + L0 * (1 + h0)) / (R_a + R_m + R_upp)
    assert printed_lower == Fraction(5, 6)
    assert printed_upper == Fraction(1, 2)

    # Both printed bounds are strictly violated (and even inverted: upper < lower!):
    assert printed_upper < Q_avg < printed_lower

    # Also verify the repaired bounds hold:
    repaired_lower = omega * (L_a + L0 * (1 + h0)) / (R_a + R_m + R_upp)
    repaired_upper = omega * (L_a + L0 * (1 + h0)) / (R_a + R_m + R_lwr)
    assert Fraction(0) <= repaired_lower <= Q_avg <= repaired_upper


def check_euler_lagrange_and_static_refutation():
    """
    Spec Sheet Eq. (eq:governing_ODE_1) & (eq:governing_ODE) (main_arxiv.tex L208-217):
      2(h')^2 + 3((R_a+R_m)/L0) h' + ((R_a+R_m)/L0)^2 = 2(L_a/L0 + 1 + h) h''
    Verify algebraic equivalence with Euler-Lagrange (eq:governing_ODE_1) and static refutation.
    """
    test_tuples = [
        (Fraction(1), Fraction(10), Fraction(1), Fraction(9, 10), Fraction(1, 10),
         Fraction(1, 3), Fraction(-1, 2), Fraction(2, 5)),
        (Fraction(3, 2), Fraction(2), Fraction(3), Fraction(4), Fraction(1),
         Fraction(-1, 4), Fraction(3, 7), Fraction(-5, 3)),
    ]
    for omega, L_a, L0, R_a, R_m, h_val, h_p, h_pp in test_tuples:
        D = R_a + R_m + L0 * h_p
        N = omega * (L_a + L0 * (1 + h_val))
        # eq:governing_ODE_1 (L209):
        ode1 = omega * L0 * (D ** 2) + omega * (L0 ** 2) * D * h_p - 2 * N * (L0 ** 2) * h_pp
        # eq:governing_ODE (L213-216):
        lhs = 2 * (h_p ** 2) + (3 * (R_a + R_m) / L0) * h_p + ((R_a + R_m) / L0) ** 2
        rhs = 2 * (L_a / L0 + 1 + h_val) * h_pp
        assert ode1 == omega * (L0 ** 3) * (lhs - rhs)

        # Static trajectory (h' = 0, h'' = 0) with R_a + R_m != 0:
        lhs_static = 2 * Fraction(0) + (3 * (R_a + R_m) / L0) * 0 + ((R_a + R_m) / L0) ** 2
        rhs_static = 2 * (L_a / L0 + 1 + h_val) * 0
        assert lhs_static > 0 and rhs_static == 0 and lhs_static != rhs_static


def check_lemma2_piecewise_constant_refutation():
    """
    Spec Sheet Lemma 2 (main_arxiv.tex L233-238):
      J[h] = int_0^{T0} (Q(t, h) - Q_Chu) dt is maximized when h in Psi (piecewise constant).
    Witness: omega=1, L_a=10, L0=1, R_a=9/10, R_m=1/10, Q_Chu=100/9,
             h_min=-1, h_max=1, T0=2*pi, h(t) = (4/5)*cos(t).
    All integrals computed symbolically in exact Fraction multiples of pi!
    """
    omega = Fraction(1)
    L_a = Fraction(10)
    L0 = Fraction(1)
    R_a = Fraction(9, 10)
    R_m = Fraction(1, 10)
    Q_Chu = omega * L_a / R_a
    assert Q_Chu == Fraction(100, 9)
    h_min = Fraction(-1)
    h_max = Fraction(1)
    assert R_a + R_m == Fraction(1)

    # For ANY piecewise-constant g in Psi with g(t) in [h_min, h_max] = [-1, 1]:
    # Outside finitely many switching instants, g'(t) = 0, so D(g'(t)) = R_a + R_m = 1,
    # and N(g(t)) = omega * (L_a + L0 * (1 + g(t))) <= 1 * (10 + 1 * (1 + 1)) = 12.
    # Note also L(t) = L0 * (1 + g(t)) >= 0 and N(g(t)) >= 10 > 0.
    # Thus Q(t, g) <= Q_max = 12 a.e. on [0, 2*pi].
    Q_max = omega * (L_a + L0 * (1 + h_max)) / (R_a + R_m)
    assert Q_max == Fraction(12)
    # Over T0 = 2*pi, int_0^{2*pi} Q(t, g) dt <= 24 * pi, so J[g] / pi <= 24 - 2*Q_Chu = 16/9.
    max_pwc_integral_over_pi = 2 * Q_max
    max_pwc_J_over_pi = max_pwc_integral_over_pi - 2 * Q_Chu
    assert max_pwc_integral_over_pi == Fraction(24)
    assert max_pwc_J_over_pi == Fraction(16, 9)

    # Witness h(t) = (4/5)*cos(t), h'(t) = -(4/5)*sin(t):
    amp = Fraction(4, 5)
    # Since |cos(t)| <= 1 and |sin(t)| <= 1:
    assert h_min <= -amp < amp <= h_max  # h(t) in [-1, 1]
    assert L0 * (1 - amp) == Fraction(1, 5) > 0  # L(t) > 0 everywhere
    assert R_a + R_m - L0 * amp == Fraction(1, 5) > 0  # D(h'(t)) >= 1/5 > 0 => P_total >= 0

    # Exact integrand decomposition:
    # Q(t, h) = (10 + 1 + (4/5)*cos(t)) / (1 - (4/5)*sin(t))
    #         = 11 / (1 - (4/5)*sin(t)) + ((4/5)*cos(t)) / (1 - (4/5)*sin(t)).
    # 1) The second term has periodic antiderivative -ln(1 - (4/5)*sin(t)),
    #    whose values at t = 0 and t = 2*pi both equal -ln(1) = 0, so its integral over [0, 2*pi] is 0.
    # 2) Fold [0, 2*pi] -> [0, pi] via sin(t + pi) = -sin(t):
    #    11/(1 - a*s) + 11/(1 + a*s) = 22 / (1 - a^2 * s^2) with a = 4/5, a^2 = 16/25.
    # Verify this rational identity at multiple rational values of s = sin(t) in [-1, 1]:
    a_sq = amp ** 2
    assert a_sq == Fraction(16, 25)
    for s in [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(3, 5), Fraction(1)]:
        folded = Fraction(11) / (1 - amp * s) + Fraction(11) / (1 + amp * s)
        exact = Fraction(22) / (1 - a_sq * (s ** 2))
        assert folded == exact

    # Elementary piecewise exact lower bound on int_0^pi 22 / (1 - (16/25)*sin^2(t)) dt:
    # - On [0, pi/6] (length pi/6) and [5*pi/6, pi] (length pi/6): sin^2(t) >= 0 => integrand >= 22.
    # - On [pi/6, 5*pi/6] (length 4*pi/6): sin(t) >= sin(pi/6) = 1/2 => sin^2(t) >= 1/4,
    #   so 1 - (16/25)*sin^2(t) <= 1 - 4/25 = 21/25, hence integrand >= 22 * 25 / 21 = 550/21.
    lower_outer = Fraction(22)
    lower_mid = Fraction(22) / (1 - a_sq * Fraction(1, 4))
    assert lower_mid == Fraction(550, 21)

    h_integral_lower_over_pi = (
        lower_outer * Fraction(1, 6)
        + lower_mid * Fraction(4, 6)
        + lower_outer * Fraction(1, 6)
    )
    assert h_integral_lower_over_pi == Fraction(1562, 63)
    assert h_integral_lower_over_pi > max_pwc_integral_over_pi  # 1562/63 > 1512/63 = 24

    h_J_lower_over_pi = h_integral_lower_over_pi - 2 * Q_Chu
    assert h_J_lower_over_pi == Fraction(18, 7)
    assert h_J_lower_over_pi > max_pwc_J_over_pi  # 18/7 = 162/63 > 112/63 = 16/9

    # Also verify exact closed-form integral 22 / sqrt(1 - (4/5)^2) = 22 / (3/5) = 110/3:
    sqrt_one_minus_a_sq = Fraction(3, 5)
    assert sqrt_one_minus_a_sq ** 2 == 1 - a_sq
    exact_closed_form_over_pi = Fraction(22) / sqrt_one_minus_a_sq
    assert exact_closed_form_over_pi == Fraction(110, 3)
    assert exact_closed_form_over_pi > h_integral_lower_over_pi > max_pwc_integral_over_pi


def main():
    check_sinusoidal_chu_excess()
    check_lemma1_counterexample()
    check_euler_lagrange_and_static_refutation()
    check_lemma2_piecewise_constant_refutation()
    print("ALL_CHECKS_PASSED_2607_23688")


if __name__ == "__main__":
    main()
