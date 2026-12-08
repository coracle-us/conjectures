#!/usr/bin/env python3
"""Independent zero-float exact verifier for arXiv:2606.11515.

Derived directly from the .tex Spec Sheet (Sections/2_Algorithm_new.tex) using
exact int / Fraction / symbolic-algebraic checks (zero float(), zero math.log/exp/sqrt).
"""

from fractions import Fraction


def cvar_box_upper(p, alpha):
    one_minus_alpha = Fraction(1) - alpha
    assert one_minus_alpha > 0
    return [pi / one_minus_alpha for pi in p]


def in_cvar_envelope(q, p, alpha):
    u = cvar_box_upper(p, alpha)
    return sum(q) == Fraction(1) and all(Fraction(0) <= qi <= ui for qi, ui in zip(q, u))


def in_cvar_envelope_int(q, p, alpha):
    u = cvar_box_upper(p, alpha)
    return sum(q) == Fraction(1) and all(Fraction(0) < qi < ui for qi, ui in zip(q, u))


def dual_objective_affine(q, loss_at_0, loss_at_1):
    """phi(q) = -min_{x in [0, 1]} sum_i q_i F_i(x) for affine F_i(x)."""
    v0 = sum(qi * a0 for qi, a0 in zip(q, loss_at_0))
    v1 = sum(qi * a1 for qi, a1 in zip(q, loss_at_1))
    return -min(v0, v1)


def exp1_taylor_lower_bound(n_terms=6):
    """Exact rational lower bound on e = exp(1) via partial sum of 1/k!."""
    s = Fraction(0)
    fact = 1
    for k in range(n_terms):
        if k > 0:
            fact *= k
        s += Fraction(1, fact)
    return s


def verify_counterexample_1_affine_stalling():
    """Verify 3-scenario affine-loss counterexample to th:blockproxcovfvalues & th:blockproxconvergence."""
    p = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    alpha = Fraction(1, 3)
    assert sum(p) == 1 and all(pi > 0 for pi in p)
    assert 0 < alpha < 1

    # F(x) = (2 - 3x, 3x - 1, -1) on X = [0, 1]
    loss_at_0 = [Fraction(2), Fraction(-1), Fraction(-1)]
    loss_at_1 = [Fraction(-1), Fraction(2), Fraction(-1)]

    q0 = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    q_star = [Fraction(1, 2), Fraction(1, 2), Fraction(0)]
    assert in_cvar_envelope_int(q0, p, alpha)
    assert in_cvar_envelope(q_star, p, alpha)

    phi_q0 = dual_objective_affine(q0, loss_at_0, loss_at_1)
    phi_qstar = dual_objective_affine(q_star, loss_at_0, loss_at_1)
    assert phi_q0 == Fraction(0)
    assert phi_qstar == Fraction(-1, 2)
    assert phi_q0 - phi_qstar == Fraction(1, 2)

    l1_dist = sum(abs(a - b) for a, b in zip(q0, q_star))
    assert l1_dist == Fraction(2, 3)

    # Verify q_star is optimal over Q (closed-form: min_x E_q[F(x)] = 3*min(q0, q1) - 1 <= 1/2)
    # Test on exact Fraction grid over Q
    u = cvar_box_upper(p, alpha)
    assert u == [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
    for i in range(13):
        for j in range(13):
            q = [Fraction(i, 24), Fraction(j, 24), Fraction(1) - Fraction(i + j, 24)]
            if in_cvar_envelope(q, p, alpha):
                phi_q = dual_objective_affine(q, loss_at_0, loss_at_1)
                assert phi_q == Fraction(1) - Fraction(3) * min(q[0], q[1])
                assert phi_q >= phi_qstar
                if q != q_star:
                    assert phi_q > phi_qstar

    # Verify q0 minimizes phi(q) (and hence gamma*phi(q) + D_psi(q, q0)) on EVERY 2-element block slice
    for fixed_idx in range(3):
        for m in range(13):
            free_a = Fraction(m, 24)
            free_b = Fraction(2, 3) - free_a
            q = [None, None, None]
            q[fixed_idx] = Fraction(1, 3)
            free_indices = [k for k in range(3) if k != fixed_idx]
            q[free_indices[0]] = free_a
            q[free_indices[1]] = free_b
            if in_cvar_envelope(q, p, alpha):
                assert dual_objective_affine(q, loss_at_0, loss_at_1) >= phi_q0

    # Exact algebraic proof that q0 minimizes on every 2-element slice:
    # - If fixed_idx in {0, 1}: min(q[0], q[1]) <= 1/3 => phi(q) >= 1 - 3*(1/3) = 0 = phi(q0).
    # - If fixed_idx == 2: q[0] + q[1] = 2/3 => min(q[0], q[1]) <= 1/3 => phi(q) >= 0 = phi(q0).
    # Plus D_psi(q, q0) >= 0 with equality iff q = q0.

    # Verify primal-dual exact subproblem optimality at (xHat, tHat) for all 3 2-element blocks
    # At q0 = (1/3, 1/3, 1/3), u_i = 1/2, exp(grad_psi(q0_i)) = (1/3)/(1/6) = 2.
    # For gamma = 1, if F_i(xHat) - tHat = 0 on i in B, then q_i^+ = u_i * 2/(1+2) = 1/3 = q0_i.
    # Derivatives of F(x): dF/dx = (-3, 3, 0).
    # Block {1, 2}: (xHat, tHat) = (0, -1), F(0) = (2, -1, -1), F_1 = F_2 = -1 = tHat.
    # Block {0, 2}: (xHat, tHat) = (1, -1), F(1) = (-1, 2, -1), F_0 = F_2 = -1 = tHat.
    # Block {0, 1}: (xHat, tHat) = (1/2, 1/2), F(1/2) = (1/2, 1/2, -1), F_0 = F_1 = 1/2 = tHat.
    dF_dx = [Fraction(-3), Fraction(3), Fraction(0)]
    witnesses = [
        ({1, 2}, Fraction(0), Fraction(-1)),
        ({0, 2}, Fraction(1), Fraction(-1)),
        ({0, 1}, Fraction(1, 2), Fraction(1, 2)),
    ]
    for B, x_hat, t_hat in witnesses:
        F_hat = [loss_at_0[i] + (loss_at_1[i] - loss_at_0[i]) * x_hat for i in range(3)]
        q_next = []
        for i in range(3):
            if i in B:
                assert F_hat[i] - t_hat == Fraction(0)
                # exp(grad_psi_i + gamma*(F_hat_i - t_hat)) = 2 * exp(0) = 2
                exp_arg = Fraction(2)
                qi_next = u[i] * exp_arg / (Fraction(1) + exp_arg)
                q_next.append(qi_next)
            else:
                q_next.append(q0[i])
        assert q_next == q0
        # Check KKT optimality: sum q_next = 1 (df/dt = 0) and E_{q_next}[dF/dx] = 0 (df/dx = 0)
        assert sum(q_next) == Fraction(1)
        assert sum(q_next[i] * dF_dx[i] for i in range(3)) == Fraction(0)

    # Verify exact exponential bound for D_psi(q_star, q0) = (1/2) * ln(27/4) < 1:
    # Since e > 65/24, e^2 > 4225/576 > 3888/576 = 27/4, hence ln(27/4) < 2, D_psi < 1.
    e_lb = exp1_taylor_lower_bound(5)
    assert e_lb == Fraction(65, 24)
    assert e_lb * e_lb > Fraction(27, 4)
    # Thus at k = 2 (sum_{j=0}^1 gamma_j = 2), D_psi(q_star, q0) / 2 < 1/2 = phi(q0) - phi(q_star).


def verify_counterexample_2_smooth_linear_fejer():
    """Verify smooth linear-phi rate and 1-step Fejer descent refutations."""
    # Case 2a: F(x) = (1, 0, 0), B = {1, 2}, gamma = 6
    # On B = {1, 2}, q0_0 = 1/3 is fixed, so phi(q) = -q_0 = -1/3 on entire slice.
    # Hence q1 = q0, phi(q0) - phi(qStar) = -1/3 - (-1/2) = 1/6.
    # Since D_psi(qStar, q0) = (1/2)*ln(27/4) < 1, D_psi(qStar, q0) / 6 < 1/6.
    phi_q0_rate = Fraction(-1, 3)
    phi_qstar_rate = Fraction(-1, 2)
    assert phi_q0_rate - phi_qstar_rate == Fraction(1, 6)
    e_lb = exp1_taylor_lower_bound(5)
    assert e_lb * e_lb > Fraction(27, 4)  # => D_psi / 6 < 1/6

    # Case 2b: F(x) = (2, 1, 0), B = {0, 1}, gamma = ln(5)
    # At tHat = 1 + ln(2)/ln(5), exp(gamma*(2 - tHat)) = 5/2, exp(gamma*(1 - tHat)) = 1/2.
    p = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    alpha = Fraction(1, 3)
    u = cvar_box_upper(p, alpha)
    q0 = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    q_star = [Fraction(1, 2), Fraction(1, 2), Fraction(0)]

    # exp(grad_psi(q0_i)) = 2
    s0_exp = Fraction(2) * Fraction(5, 2)  # = 5
    s1_exp = Fraction(2) * Fraction(1, 2)  # = 1
    q1 = [
        u[0] * s0_exp / (Fraction(1) + s0_exp),  # 1/2 * 5/6 = 5/12
        u[1] * s1_exp / (Fraction(1) + s1_exp),  # 1/2 * 1/2 = 1/4
        q0[2],                                   # 1/3
    ]
    assert q1 == [Fraction(5, 12), Fraction(1, 4), Fraction(1, 3)]
    assert in_cvar_envelope_int(q1, p, alpha)
    assert sum(q1) == Fraction(1)

    # Exact rational comparison of exp(2 * D_psi(q_star, q1)) vs exp(2 * D_psi(q_star, q0)):
    # 2 * D_psi(q_star, q) = ln( (u0/q0) * (u1/q1) * (u2/(u2 - q2)) ) since q_star = (1/2, 1/2, 0).
    exp_2D_q0 = (u[0] / q0[0]) * (u[1] / q0[1]) * (u[2] / (u[2] - q0[2]))
    exp_2D_q1 = (u[0] / q1[0]) * (u[1] / q1[1]) * (u[2] / (u[2] - q1[2]))
    assert exp_2D_q0 == Fraction(27, 4)
    assert exp_2D_q1 == Fraction(36, 5)
    # 36/5 = 144/20 > 135/20 = 27/4 => D_psi(q_star, q1) > D_psi(q_star, q0)!
    assert exp_2D_q1 > exp_2D_q0


def verify_counterexample_3_subprob_nonantitone():
    """Verify th:convergencesubprob counterexample when beta_j is increasing."""
    # n=2, d=1, p=(1/2, 1/2), alpha=1/2, gamma=1, q=(1/2, 1/2), B={0,1}, X=[0,1], F(x)=(x, x)
    # xStar = 0, R = 1, B_bound = 1, T = 2, beta = [1/10, 1/2], x0 = 1, G = g = 1.
    T = 2
    R = Fraction(1)
    B_bound = Fraction(1)
    beta = [Fraction(1, 10), Fraction(1, 2)]

    x = [Fraction(1)]
    for j in range(T - 1):
        xj_next = min(Fraction(1), max(Fraction(0), x[j] - beta[j] * Fraction(1)))
        x.append(xj_next)
    assert x == [Fraction(1), Fraction(9, 10)]

    # Minimizer t_j of f^B(x_j, t; q) = t + 2 * ln(1 + exp(x_j - t)) is t_j = x_j,
    # giving f^B(xBar, tBar; q) - f^B_* = xBar - xStar (since 2*ln(2) cancels exactly).
    x_bar = sum(x) / Fraction(T)
    assert x_bar == Fraction(19, 20)

    lhs_gap = x_bar - Fraction(0)
    rhs_bound = (R * R) / (Fraction(2 * T) * beta[T - 1]) + (
        Fraction(1, 2 * T) * sum(bj * B_bound * B_bound for bj in beta)
    )
    assert lhs_gap == Fraction(19, 20)
    assert rhs_bound == Fraction(13, 20)
    assert lhs_gap > rhs_bound


def verify_counterexample_4_adjusted_fermi_dirac_sign():
    """Verify plus-sign error in Remark 'Adjusted exponentially smoothed CVaR'."""
    # n=2, p=(1/2, 1/2), alpha=1/3, gamma=1, X=(0, 0).
    # u_i = p_i / (1 - alpha) = 3/4.
    # For q = (3/8, 3/8) in [0, 3/4]^2, exp(0) = 1 attains the sup at t = 0:
    # Target RHS: min_t { t + (3/2) ln(1 + exp(-t)) } = (3/2) ln(2).
    # Paper's hat_psi(q) = psi(q) + adj where adj = sum_i u_i ln(u_i) = (3/2) ln(3/4):
    # LHS max_q { -t(q0+q1) - (psi(q) + adj) } at t = 0 has value
    # -psi(3/8, 3/8) - adj = -(3/2)(ln(3/8) + ln(3/8))? Wait: u_i = 3/4, q_i = 3/8, u_i - q_i = 3/8:
    # psi(3/8, 3/8) = 2 * [ (3/8) ln(3/8) + (3/8) ln(3/8) ] = (3/2) ln(3/8).
    # So -psi(3/8, 3/8) - adj = -(3/2) ln(3/8) - (3/2) ln(3/4) = (3/2) ln(2) - 3 ln(3/4).
    #Wait: check C_alpha = -(1/(gamma*(1-alpha))) * E_p[ln(p/(1-alpha))] = -(3/2) ln(3/4).
    # -psi(3/8, 3/8) = -(3/2) ln(3/8) = (3/2) ln(2) - (3/2) ln(3/4) = RHS + C_alpha.
    # Adding +adj in hat_psi subtracts adj in -hat_psi, giving RHS + 2 * C_alpha != RHS since 3/4 != 1!
    p = [Fraction(1, 2), Fraction(1, 2)]
    alpha = Fraction(1, 3)
    u = cvar_box_upper(p, alpha)
    assert u == [Fraction(3, 4), Fraction(3, 4)]
    # Check u_i != 1 so C_alpha = -(3/2) * sum_i ... != 0; specifically product_i u_i^{u_i} != 1
    assert u[0] < Fraction(1) and u[1] < Fraction(1)
    # Exp of 2 * C_alpha is (4/3)^3 = 64/27 != 1:
    exp_double_C = (Fraction(1) / u[0]) ** 3
    assert exp_double_C == Fraction(64, 27)
    assert exp_double_C != Fraction(1)


def main():
    verify_counterexample_1_affine_stalling()
    verify_counterexample_2_smooth_linear_fejer()
    verify_counterexample_3_subprob_nonantitone()
    verify_counterexample_4_adjusted_fermi_dirac_sign()
    print("ALL_CHECKS_PASSED_2606_11515")


if __name__ == "__main__":
    main()
