#!/usr/bin/env python3
"""Independent zero-float exact verifier for arXiv:2607.08343 (v1 & v2).

Derived directly from the .tex Spec Sheet (chaplygin_polytropic_KS_FTvarxiv.tex)
using exact int / Fraction / symbolic polynomial arithmetic (zero floats).
"""

from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Exact KS Geometry & Field Equations for Power-Law Scale Factors
# ---------------------------------------------------------------------------

def ks_powerlaw_eval(F_val, F_T, F_TT, b0, c0, b, c, t):
    """Evaluate T, Tdot, RHS_16 (kappa*rho), RHS_17, RHS_18, and G_rp at t > 0
    for A2 = b0 * t^b, A3 = c0 * t^c (only c=1 or integer b,c needed as Fractions).
    """
    A2 = b0 * (t ** b)
    A3 = c0 * (t ** c)
    H2 = Fraction(b) / t
    H3 = Fraction(c) / t
    d2A2_A2 = Fraction(b * (b - 1)) / (t * t)
    d2A3_A3 = Fraction(c * (c - 1)) / (t * t)
    T = 2 * H3 * (H3 + 2 * H2) - Fraction(2) / (A3 * A3)
    # T(t) = 2*c*(c+2b)/t^2 - 2/(c0^2 * t^{2c})
    Tdot = Fraction(-4 * c * (c + 2 * b)) / (t ** 3) + Fraction(4 * c) / (c0 * c0 * (t ** (2 * c + 1)))

    fval = F_val(T)
    ft = F_T(T)
    ftt = F_TT(T)

    rhs16 = -Fraction(1, 2) * (fval - T * ft) + ft * (Fraction(1) / (A3 * A3) + 2 * H2 * H3 + H3 * H3)
    rhs17 = Fraction(1, 2) * (fval - T * ft) - 2 * ftt * Tdot * H3 - ft * (Fraction(1) / (A3 * A3) + 2 * d2A3_A3 + H3 * H3)
    rhs18 = Fraction(1, 2) * (fval - T * ft) - ftt * Tdot * (H3 + H2) - ft * (d2A2_A2 + d2A3_A3 + H2 * H3)
    g_rp = 2 * H2 * H3 - 2 * d2A3_A3
    return T, Tdot, rhs16, rhs17, rhs18, g_rp, H2, H3


def verify_eqs_17_18_20_and_conservation():
    """Verify pressure-sign errata on Eqs. (17)-(18) vs Eq. (20) & fluid conservation."""
    # F(T) = -2 + T^2 / 128, A2(t) = t^2, A3(t) = t, kappa = 1
    F_val = lambda T: Fraction(-2) + (T * T) / Fraction(128)
    F_T = lambda T: T / Fraction(64)
    F_TT = lambda T: Fraction(1, 64)

    T, Tdot, rhs16, rhs17, rhs18, g_rp, H2, H3 = ks_powerlaw_eval(
        F_val, F_T, F_TT, Fraction(1), Fraction(1), 2, 1, Fraction(1)
    )
    assert T == Fraction(8)
    assert Tdot == Fraction(-16)
    assert rhs16 == Fraction(2)
    assert rhs17 == Fraction(-1)
    assert rhs18 == Fraction(-1)
    assert g_rp == Fraction(4)

    # At t = 1, F_T(t) = 8/(64 t^2), so d/dt ln(F_T) = -2/t = -2.
    dt_ln_FT = Fraction(-2)
    ft = F_T(T)
    assert ft == Fraction(1, 8)
    # Printed -kappa * p_r = rhs17 => p_r = 1, rho = 2:
    rho = rhs16
    p_r_printed = -rhs17
    assert rho == Fraction(2) and p_r_printed == Fraction(1)
    eq20_printed = (rho + p_r_printed + ft * g_rp) / (2 * H3)
    eq20_alt = (-(rho + p_r_printed) / ft + g_rp) / (2 * H3)
    assert eq20_printed == Fraction(7, 4) != dt_ln_FT
    assert eq20_alt == Fraction(-10) != dt_ln_FT
    # Repaired formula: d/dt ln F_T = (-kappa*(rho + p_r_repaired) + F_T * G_rp) / (2 * F_T * H_3):
    p_r_repaired = rhs17
    eq20_repaired = (-(rho + p_r_repaired) + ft * g_rp) / (2 * ft * H3)
    assert eq20_repaired == dt_ln_FT

    # Check conservation law CLfluid along t > 0:
    # V(t) = t^4, rho(t) = 1 + 1/t^4, drho/dt = -4/t^5.
    for t_num in [1, 2, 3]:
        t = Fraction(t_num)
        _, _, r16, r17, r18, _, h2, h3 = ks_powerlaw_eval(
            F_val, F_T, F_TT, Fraction(1), Fraction(1), 2, 1, t
        )
        assert r16 == Fraction(1) + Fraction(1) / (t ** 4)
        assert r17 == Fraction(-1) and r18 == Fraction(-1)
        drho_dt = Fraction(-4) / (t ** 5)
        # With repaired +kappa p = rhs17 = -1:
        assert drho_dt + (h2 + 2 * h3) * (r16 + r17) == Fraction(0)
        # With printed -kappa p_lit = rhs17 => p_lit = +1:
        assert drho_dt + (h2 + 2 * h3) * (r16 + (-r17)) != Fraction(0)


def verify_polytropic_exponent_erratum():
    """Verify Eq. (35)-(36) polytropic density exponent sign error."""
    C, K, Gamma, V = Fraction(3), Fraction(1), Fraction(2), Fraction(1)
    # Printed: rho(V) = (C V^{1-Gamma} - K)^{1/(Gamma-1)} = 3/V - 1
    rho_printed = C / V - K
    drho_printed_dV = -C / (V * V)
    p_printed = K * (rho_printed ** 2)
    assert rho_printed == Fraction(2)
    assert V * drho_printed_dV == Fraction(-3)
    assert -(rho_printed + p_printed) == Fraction(-6)
    assert V * drho_printed_dV != -(rho_printed + p_printed)

    # Repaired: rho_tilde(V) = (C V^{Gamma-1} - K)^{1/(1-Gamma)} = 1 / (3*V - 1)
    rho_rep = Fraction(1) / (C * V - K)
    drho_rep_dV = -C / ((C * V - K) ** 2)
    p_rep = K * (rho_rep ** 2)
    assert rho_rep == Fraction(1, 2)
    assert V * drho_rep_dV == Fraction(-3, 4) == -(rho_rep + p_rep)


def verify_powerlaw_cauchy_euler_and_two_mode_nogo():
    """Verify Section 4 power-law Euler ODE and two-mode no-go results."""
    # b0=1, c0=1, b=2, c=1, kappa=1, t=1 => T=8
    # For F(T) = T^k (k = 2, 3, 4), compute c_rho(k) = rhs16 / T^k and compare to k(k-1) + gamma1*k + gamma0:
    c_rho = []
    for k in [2, 3, 4]:
        _, _, r16, _, _, _, _, _ = ks_powerlaw_eval(
            lambda T, k=k: T ** k,
            lambda T, k=k: k * (T ** (k - 1)),
            lambda T, k=k: k * (k - 1) * (T ** (k - 2)),
            Fraction(1), Fraction(1), 2, 1, Fraction(1),
        )
        c_rho.append(r16 / (Fraction(8) ** k))
    # First differences of c_rho are constant (since rhs16 is linear in k), whereas
    # second difference of k(k-1) + gamma1*k + gamma0 is 2 != 0!
    second_diff_crho = c_rho[2] - 2 * c_rho[1] + c_rho[0]
    assert second_diff_crho == Fraction(0)
    # Solving k(k-1) + gamma1*k + gamma0 = c_rho[k-2] for k=2,3 gives gamma1, gamma0 that fail at k=4 by 2:
    gamma1 = (c_rho[1] - c_rho[0]) - Fraction(4)
    gamma0 = c_rho[0] - Fraction(2) - 2 * gamma1
    val_k4 = Fraction(4 * 3) + gamma1 * 4 + gamma0
    assert val_k4 - c_rho[2] == Fraction(2)

    # Also test gamma0 = 0 on F(T) = -2 + T^2/128 at t=1 (T=8) vs t=2 (T=2):
    F_val = lambda T: Fraction(-2) + (T * T) / Fraction(128)
    F_T = lambda T: T / Fraction(64)
    F_TT = lambda T: Fraction(1, 64)
    T1, _, r16_1, _, _, _, _, _ = ks_powerlaw_eval(F_val, F_T, F_TT, Fraction(1), Fraction(1), 2, 1, Fraction(1))
    T2, _, r16_2, _, _, _, _, _ = ks_powerlaw_eval(F_val, F_T, F_TT, Fraction(1), Fraction(1), 2, 1, Fraction(2))
    # At T = 8: T^2 F_TT + gamma1 * T * F_T = 1 + gamma1 * 1 = r16_1 = 2 => gamma1 = 1
    g1_at_1 = (r16_1 - T1 * T1 * F_TT(T1)) / (T1 * F_T(T1))
    # At T = 2: T^2 F_TT + gamma1 * T * F_T = 1/16 + gamma1 * (1/16) = r16_2 = 17/16 => gamma1 = 16
    g1_at_2 = (r16_2 - T2 * T2 * F_TT(T2)) / (T2 * F_T(T2))
    assert g1_at_1 == Fraction(1) and g1_at_2 == Fraction(16) and g1_at_1 != g1_at_2

    # Two-mode no-go: for b0=1, c0=1, b=2 (T_* = 8 > 0), rhs16(T^m) = (-1/2 + 5m/4) * T^m.
    # Linear in m, so at most one root m = 2/5; cannot vanish for both m1 != m2!
    assert c_rho[0] == Fraction(-1, 2) + Fraction(5, 4) * 2  # = 2
    assert c_rho[1] == Fraction(-1, 2) + Fraction(5, 4) * 3  # = 13/4
    assert c_rho[2] == Fraction(-1, 2) + Fraction(5, 4) * 4  # = 9/2


def verify_shifted_euler_exp_nogo_and_table3():
    """Verify Section 5 shifted Euler chain-rule sign, exponential no-go, and Table 3 collapse."""
    # 1. Chain-rule counterexample: T0=4, Gamma1=2, Gamma0=-2, mu=1, T=2 (X=2)
    T0, Gamma1, Gamma0, mu, T = Fraction(4), Fraction(2), Fraction(-2), Fraction(1), Fraction(2)
    assert mu * (mu - 1) + Gamma1 * mu + Gamma0 == Fraction(0)
    X = T0 - T
    # F(T) = (T0 - T)^1 => F_T = -1, F_TT = 0
    shifted_euler_T = X * X * Fraction(0) + Gamma1 * X * Fraction(-1) + Gamma0 * X
    assert shifted_euler_T == Fraction(-8) != Fraction(0)

    # 2. Exponential Euler no-go: b0=1, c0=1, b=2, c=1, kappa=1 => T0 = 10.
    # For F1(T) = -2: rhs16 = 1, rhs17 = -1, rhs18 = -1, so Gamma0 * (-2) = 1 => Gamma0 = -1/2.
    # For F2(T) = P(X) * exp(-X/4) - 2 where P(X) = 4 X^2 + 32 X + 128:
    # Let's differentiate F2 w.r.t. T (using d/dT = -d/dX):
    # P'(X) = 8X + 32, P''(X) = 8.
    # F2_T(X) = -[P'(X) - (1/4) P(X)] * exp(-X/4) = -[-X^2] * exp(-X/4) = X^2 * exp(-X/4)!
    # F2_TT(X) = -(2X - (1/4) X^2) * exp(-X/4) = ((1/4) X^2 - 2X) * exp(-X/4)!
    # Wait: let's check both P'(X) - P(X)/4 = 8X + 32 - (X^2 + 8X + 32) = -X^2! Exact!
    # Check isotropy rhs17 == rhs18 for F2:
    # 2c(b-c) X F_TT - [X/2 + (2c+b)(c-b)] F_T = 2 X ((1/4)X^2 - 2X) - (X/2 - 4) X^2
    # = (1/2) X^3 - 4 X^2 - (1/2) X^3 + 4 X^2 = 0 identically!
    # Now evaluate rhs16(F2) = -1/2 * (F2 - (10 - X)*F2_T) + F2_T * (X/2 + 5):
    # Note -1/2 * (-2) = +1, while on LHS of shiftedEulerOpX/T, Gamma0 * (-2) = +1 (since Gamma0 = -1/2).
    # Canceling the +1 = +1 from the -2 constant term, exp(-X/4) is a positive common factor on BOTH sides!
    for X_val in [Fraction(16), Fraction(20)]:
        P = 4 * X_val ** 2 + 32 * X_val + 128
        F2_T_over_e = X_val ** 2
        F2_TT_over_e = Fraction(1, 4) * X_val ** 2 - 2 * X_val
        # Coefficient of exp(-X/4) in rhs16:
        # -1/2 * P + ((10 - X)/2 + X/2 + 5) * F2_T_over_e = -1/2 * P + 10 * X^2
        rhs16_over_e = -Fraction(1, 2) * P + Fraction(10) * F2_T_over_e
        # Coefficient of exp(-X/4) in X^2 F_TT +/- Gamma1 * X * F_T + (-1/2) * P:
        # Solve for +/- Gamma1:
        gamma1_signed = (rhs16_over_e - (X_val ** 2 * F2_TT_over_e - Fraction(1, 2) * P)) / (X_val * F2_T_over_e)
        if X_val == Fraction(16):
            g1_at_16 = gamma1_signed
        else:
            g1_at_20 = gamma1_signed
    # At X = 16: F2_T = 256, F2_TT = 32; 10 X^2 = 2560; X^2 F_TT = 256*32 = 8192;
    # (2560 - 8192) / (16 * 256) = -5632 / 4096 = -11/8!
    # At X = 20: 10 X^2 = 4000; F2_TT = 60; X^2 F_TT = 24000;
    # (4000 - 24000) / (20 * 400) = -20000 / 8000 = -5/2!
    assert g1_at_16 == Fraction(-11, 8)
    assert g1_at_20 == Fraction(-5, 2)
    assert g1_at_16 != g1_at_20 and g1_at_16 != -g1_at_20

    # 3. Table 3 isotropy collapse for any finite sum sum a_i X^{p_i}:
    # Isotropy on exponential branch gives 2c(b-c) X F_TT - [X/2 + (2c+b)(c-b)] F_T = 0.
    # For F_T = sum c_i X^{q_i} with distinct exponents q_1 < ... < q_m and c_m != 0,
    # the highest power on LHS is -(1/2) c_m X^{q_m + 1} (from -(X/2)*F_T), which has NO
    # matching term unless c_m = 0! Hence F_T = 0 and F_TT = 0 identically.
    # Explicit exact Fraction check on a representative Table 3 finite power sum F(T) = a0 + a1*X + a2*X^2 + a3*X^3:
    # Here b=2, c=1 => 2c(b-c)=2, (2c+b)(c-b)=-4, so isotropy residual = 2*X*F_TT - (X/2 - 4)*F_T.
    # Since F(T) = sum_{k=0}^3 a_k (T0 - T)^k, F_T = -(a1 + 2*a2*X + 3*a3*X^2), F_TT = 2*a2 + 6*a3*X.
    for a1, a2, a3 in [(Fraction(1), Fraction(0), Fraction(0)),
                       (Fraction(1), Fraction(2), Fraction(0)),
                       (Fraction(1), Fraction(-1), Fraction(3))]:
        residuals = []
        for X_t in [Fraction(1), Fraction(2), Fraction(3), Fraction(5)]:
            FT_t = -(a1 + 2 * a2 * X_t + 3 * a3 * (X_t ** 2))
            FTT_t = 2 * a2 + 6 * a3 * X_t
            iso_res = 2 * X_t * FTT_t - (X_t / 2 - 4) * FT_t
            residuals.append(iso_res)
        assert any(r != Fraction(0) for r in residuals), "Nonconstant finite power sum cannot satisfy isotropy!"
        # Specifically verify the top-degree coefficient is +(1/2)*deg*a_deg != 0:
        if a3 != 0:
            # Polynomial in X of degree 3 has coeff of X^3 equal to (3/2)*a3 != 0
            # Check exact 3rd finite difference (step 1) = 6 * (3/2) * a3 = 9 * a3
            vals = []
            for X_int in range(1, 5):
                Xv = Fraction(X_int)
                FT_v = -(a1 + 2 * a2 * Xv + 3 * a3 * (Xv ** 2))
                FTT_v = 2 * a2 + 6 * a3 * Xv
                vals.append(2 * Xv * FTT_v - (Xv / 2 - 4) * FT_v)
            d3 = vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0]
            assert d3 == 9 * a3 != 0


def verify_de_sitter_obstruction_and_sign():
    """Verify Section 6 anisotropic de Sitter obstruction & TdScondition sign error."""
    # F(T) = T + (1/8)*T^2, b = 1/2, c = 1, T0 = 2*1*(1 + 1) = 4, kappa = 1, A = 25, alpha = 1, rho_inf = 5
    b, c, kappa = Fraction(1, 2), Fraction(1), Fraction(1)
    T0 = 2 * c * (c + 2 * b)
    assert T0 == Fraction(4)
    F_T0 = T0 + Fraction(1, 8) * T0 * T0
    FT_T0 = Fraction(1) + Fraction(1, 4) * T0
    FTT_T0 = Fraction(1, 4)
    assert F_T0 == Fraction(6) and FT_T0 == Fraction(2) and FTT_T0 == Fraction(1, 4)

    # Leading-order viable at T0:
    assert FT_T0 > 0 and FTT_T0 > 0

    # Exact de Sitter limit (1/A3^2 -> 0, T -> T0) of RHS_16 and RHS_17:
    # RHS_16(T0) = -(1/2)(F(T0) - T0*FT(T0)) + FT(T0)*(2*b*c + c^2) = -(1/2)*F(T0) + T0*FT(T0)
    lim_rhs16 = -Fraction(1, 2) * (F_T0 - T0 * FT_T0) + FT_T0 * (2 * b * c + c * c)
    rho_inf = Fraction(5)  # 25^(1/2)
    assert lim_rhs16 == kappa * rho_inf == Fraction(5)

    # Printed Eq. (80) TdScondition claims F(T0) - 2*T0*F_T(T0) = 2*kappa*rho_inf:
    lhs_tds = F_T0 - 2 * T0 * FT_T0
    assert lhs_tds == Fraction(-10)
    assert lhs_tds == -2 * kappa * rho_inf
    assert lhs_tds != 2 * kappa * rho_inf

    # Anisotropic de Sitter obstruction (b != c, FT(T0) != 0):
    # lim_rhs17 = (1/2)(F(T0) - T0*FT(T0)) - FT(T0)*(3*c^2)
    lim_rhs17 = Fraction(1, 2) * (F_T0 - T0 * FT_T0) - FT_T0 * (3 * c * c)
    assert lim_rhs16 + lim_rhs17 == 2 * c * (b - c) * FT_T0
    assert lim_rhs16 + lim_rhs17 == Fraction(-2) != Fraction(0)


def main():
    verify_eqs_17_18_20_and_conservation()
    verify_polytropic_exponent_erratum()
    verify_powerlaw_cauchy_euler_and_two_mode_nogo()
    verify_shifted_euler_exp_nogo_and_table3()
    verify_de_sitter_obstruction_and_sign()
    print("ALL_CHECKS_PASSED_2607_08343")


if __name__ == "__main__":
    main()
