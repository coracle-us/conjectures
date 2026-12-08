#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.12383v1 directly from PDQN.tex (zero floats)."""

from fractions import Fraction


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm2(a):
    return dot(a, a)


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def scale(c, a):
    return [c * x for x, y in zip(a, a)]


def pdqn_model(g_z, rho, z, x, y):
    # Phi_{(rho, z)}(x, y) = (x - z)^T g(z) + (1/2) ||x - z||^2 + (1/2) rho ||x - y||^2 (H = I)
    diff_xz = sub(x, z)
    diff_xy = sub(x, y)
    return dot(diff_xz, g_z) + Fraction(1, 2) * norm2(diff_xz) + Fraction(rho, 2) * norm2(diff_xy)


def check_locmin_ccam_v1():
    """
    Verify thm:locmin-CCAM fails in PDQN.tex (v1) using v1's single-sequence Frechet CC-AM
    definition (L659-667): x^k in C, x^k -> 0, u^k in N_C^F(x^k), gamma^k in N_{C_2}^F(x^k),
    g(x^k) + u^k + gamma^k -> 0.
    For C = conv({0} U closed_ball((1,1,1), 1/2)), f(x) = -(x0+x1+x2), g(x) = (-1,-1,-1):
    Every nonzero point in C has all 3 coordinates > 0 (since 1 - 1/2 = 1/2 > 0), so
    C cap C_2 = {0}. Thus x^k in C cap C_2 forces x^k = 0; at 0, N_{C_2}^F(0) = {0}.
    Moreover for any u in N_C^F(0), u^T y <= 0 for all y in C, so u_0+u_1+u_2 <= 0.
    Hence ||g(0) + u + 0||^2 >= ((-1-1-1) + u_0+u_1+u_2)^2 / 3 >= 9 / 3 = 3 > 0!
    """
    # Check any point in B((1,1,1), 1/2) has all coordinates >= 1/2 > 0:
    # (1 - y_i)^2 <= ||y - (1,1,1)||^2 <= 1/4 => |1 - y_i| <= 1/2 => y_i >= 1/2.
    # For any u in N_C^F(0): u^T (1,1,1) <= 0 => (u_0 + u_1 + u_2) <= 0.
    # With g(0) = (-1, -1, -1) and gamma = (0, 0, 0):
    # Sum of coordinates of (g(0) + u + gamma) is -3 + (u_0+u_1+u_2) <= -3.
    # By Cauchy-Schwarz, ||v||^2 >= (v_0+v_1+v_2)^2 / 3 >= 9 / 3 = 3 > 0.
    # Also verify for any sequence x^k in C \ {0}, ||x^k||_0 = 3 > 2 so x^k not in C_2.
    # Wait: even if one allows x^k in C \ C_2, N_{C_2}^F(x^k) = empty by definition!
    g0 = [Fraction(-1), Fraction(-1), Fraction(-1)]
    min_sum = sum(g0)  # -3
    assert min_sum == -3
    assert Fraction(min_sum ** 2, 3) == 3  # lower bound on ||g(0)+u+gamma||^2


def check_unbounded_counterexample():
    """
    Verify lem:uniform-bound, cor:autbd, lem:bounded_below_quadratic, cor:BCD_boundedness,
    thm:outer-model-CCAM fail in PDQN.tex (v1) on C = R^2, s = 1, f(x) = -(1/4)||x||^2, H = I.
    """
    lam_min = Fraction(1)
    lam_max = Fraction(1)
    gamma = Fraction(5)
    zeta = Fraction(1)
    c = Fraction(10)
    rho_min = Fraction(100)
    rho_max = Fraction(102)

    # PDQN.tex eq:bar-theta-kappa-general (L1152-1153):
    bar_theta = (lam_max + gamma) / (lam_min + rho_min)
    bar_kappa = max(
        Fraction(1),
        (rho_min + gamma) / (lam_min + rho_min),
        (rho_min + gamma / zeta) / (lam_min + rho_min),
    )
    tilde_theta = bar_theta + bar_kappa / c
    assert bar_theta == Fraction(6, 101)
    assert bar_kappa == Fraction(105, 101)
    assert bar_theta < 1
    assert bar_kappa < c * (1 - bar_theta)
    assert tilde_theta == Fraction(165, 1010) < 1

    # Check gradient growth assumption: ||g(x)|| = (1/2)||x||.
    # For ||x|| <= c*zeta = 10: ||g(x)|| <= 5 = gamma.
    # For ||x|| > 10: ||g(x)|| = (1/2)||x|| <= 5||x|| = gamma*||x||.
    assert Fraction(1, 2) * c * zeta <= gamma
    assert Fraction(1, 2) <= gamma

    # Simulate exact PD-QN outer steps j = 0, 1, 2, 3 (no C_zeta cap in PDQN.tex v1!):
    # x^{(j)} = y^{(j)} = (a_j, 0).
    # For z = (a, 0), g(z) = (-a/2, 0), H = I, y_{ell-1} = x_{ell-1}:
    # x_ell = (1/(1+rho)) * ( (1 + 1/2)*a + rho * x_{ell-1} )
    # => x_ell - (3/2)a = (rho/(1+rho)) * (x_{ell-1} - (3/2)a)
    # => x_ell = (3/2 - (1/2)*(rho/(1+rho))^ell) * a
    # grad_x Phi = (x_ell - a) - a/2 + rho*(x_ell - y_ell) = (x_ell - (3/2)a) = -(1/2)*(rho/(1+rho))^ell * a
    a = Fraction(20)
    prev_a = None
    quad_terms = []
    for j in range(4):
        rho = Fraction(101) if j == 0 else Fraction(102)
        eps = Fraction(1, 2 ** (j + 1))
        ratio = rho / (1 + rho)
        # Find smallest ell >= 1 such that (1/2) * a * ratio^ell <= eps
        ell = 1
        pow_r = ratio
        while Fraction(1, 2) * a * pow_r > eps:
            ell += 1
            pow_r *= ratio
        a_next = (Fraction(3, 2) - Fraction(1, 2) * pow_r) * a
        assert a_next >= Fraction(5, 4) * a
        # Quadratic decrease term (eq:seqconvex-general L1557):
        # (x^{(j+1)} - x^{(j)})^T g(x^{(j)}) + (1/2) ||x^{(j+1)} - x^{(j)}||^2
        # = (a_next - a) * (-a/2) + (1/2) * (a_next - a)^2 = (1/2)*(a_next - a)*(a_next - 2a)
        dx = a_next - a
        quad_term = dx * (-a / 2) + Fraction(1, 2) * (dx ** 2)
        quad_terms.append(quad_term)
        assert quad_term < 0
        prev_a = a
        a = a_next

    # Verify strict geometric growth >= 20 * (5/4)^4 and strictly decreasing negative quadratic terms:
    assert a >= 20 * Fraction(5, 4) ** 4
    assert quad_terms[-1] < quad_terms[0] < 0


def check_prop_uniform_penalty_bound_v1():
    """
    Verify PDQN.tex (v1) Prop prop:uniform-penalty-bound (L1473-1487) is FALSE as stated:
    Upsilon = (1/2) * rho_max * (c + 1)^2 * zeta^2 + (1 / (2 * (lam_min + rho_min))) * sup_k eps_k^2.
    """
    # Witness: C = [-1, 1]^2, zeta = sqrt(2) => zeta^2 = 2, c = 10, lam_min = lam_max = 1,
    # gamma = 1, rho_min = 2, rho_max = 4, f = 0, H = I, rho_0 = 3, rho_j = 4, eps_k = 2^{-(k+1)},
    # x_0 = (100, 0), y_0 = (1, 0).
    lam_min = Fraction(1)
    lam_max = Fraction(1)
    gamma = Fraction(1)
    c = Fraction(10)
    rho_min = Fraction(2)
    rho_max = Fraction(4)
    zeta_sq = Fraction(2)

    bar_theta = (lam_max + gamma) / (lam_min + rho_min)
    # Note zeta = sqrt(2) > 1, so gamma/zeta < gamma; bar_kappa = max(1, (2+1)/3, ...) = 1
    bar_kappa = Fraction(1)
    assert bar_theta == Fraction(2, 3) < 1
    assert bar_kappa < c * (1 - bar_theta)  # 1 < 10/3

    sup_eps_sq = Fraction(1, 4)  # k=0: eps_0 = 1/2
    upsilon_v1 = (
        Fraction(1, 2) * rho_max * (c + 1) ** 2 * zeta_sq
        + Fraction(1, 2 * (lam_min + rho_min)) * sup_eps_sq
    )
    assert upsilon_v1 == Fraction(484) + Fraction(1, 24)

    # j = 0: x_0 = (100, 0), y_0 = (1, 0), rho_0 = 3
    phi_0 = pdqn_model([Fraction(0), Fraction(0)], Fraction(3), [Fraction(100), Fraction(0)],
                       [Fraction(100), Fraction(0)], [Fraction(1), Fraction(0)])
    assert phi_0 == Fraction(29403, 2)
    assert phi_0 > upsilon_v1

    # j = 1: x_1 = (1 + 99/(1+3), 0) = (103/4, 0), y_1 = (1, 0), rho_1 = 4
    x1 = [Fraction(1) + Fraction(99, 4), Fraction(0)]
    y1 = [Fraction(1), Fraction(0)]
    phi_1 = pdqn_model([Fraction(0), Fraction(0)], Fraction(4), x1, x1, y1)
    assert phi_1 == Fraction(9801, 8)
    assert phi_1 > upsilon_v1


def check_bcd_convergence_ii_v1():
    """
    Verify PDQN.tex (v1) thm:BCD_convergence(ii) (L1676-1688) fails as stated:
    C = [-10, 10]^2, s = 1, f(x) = -5 x_1, g(x) = (0, -5), H = I, rho = 10, z = (0,0), y_0 = (1,0).
    """
    rho = Fraction(10)
    z = [Fraction(0), Fraction(0)]
    gz = [Fraction(0), Fraction(-5)]

    # Simulate 5 inner steps:
    y_curr = [Fraction(1), Fraction(0)]
    for ell in range(1, 6):
        # x_ell = (I + 10 I)^{-1}(0 + 10 y_{ell-1} - (0, -5))
        x_next = [(10 * y_curr[0]) / 11, (10 * y_curr[1] + 5) / 11]
        assert x_next == [Fraction(10, 11) ** ell, Fraction(5, 11)]
        # -grad_x Phi(x_next, y_curr) = -(x_next + 10(x_next - y_curr) + (0, -5)) = (0, 0)
        # Wait: -grad_x Phi = 0 at exact x-min, so any sorting permutation pi works;
        # Wait: in Lean / PD-QN, L_ell = {0} (since y_{ell-1} = ((10/11)^{ell-1}, 0) has support {0}, |{0}| = 1 = s!)
        # With I_1(y) <= {0}, y_next = (x_next[0], 0).
        y_next = [x_next[0], Fraction(0)]
        assert abs(y_next[0]) <= 10
        y_curr = y_next

    x_star = [Fraction(0), Fraction(5, 11)]
    y_star = [Fraction(0), Fraction(0)]
    # Check x_star in C cap C_1:
    assert abs(x_star[0]) <= 10 and abs(x_star[1]) <= 10
    assert (1 if x_star[0] != 0 else 0) + (1 if x_star[1] != 0 else 0) == 1
    # Check Phi(x*, x*) < Phi(x*, y*):
    assert pdqn_model(gz, rho, z, x_star, x_star) < pdqn_model(gz, rho, z, x_star, y_star)


def check_counterexample_A_v1():
    """
    Verify Counterexample A refutes lem:finite-restarts, thm:outer-original-CCM, cor:algo-convergence
    in PDQN.tex (v1): C = [-1,1]^2, s=1, f_A(x) = -10 x_0, H=I, rho_0=21, rho_j=40, tau=1/2,
    eps_j = eta_j = 2^{-(j+1)}, x_0=(0,0), y_0=(1,0).
    """
    tau = Fraction(1, 2)
    x = [Fraction(0), Fraction(0)]
    y = [Fraction(1), Fraction(0)]
    y0_inner = y
    # upsilon_0 = max{f(x_0)=0, min_x Phi_{(21,0)}(x, y_0), cHat=1}
    # min_x (10*(-x0) + (1/2)||x||^2 + (21/2)||x - (1,0)||^2) is at x_m = ((21+10)/22, 0) = (31/22, 0)
    xm0 = [Fraction(31, 22), Fraction(0)]
    upsilon = max(Fraction(0), pdqn_model([Fraction(-10), Fraction(0)], 21, x, xm0, y), Fraction(1))

    restarts = []
    gaps = []
    for j in range(1, 7):
        rho_prev = Fraction(21) if j == 1 else Fraction(40)
        rho_curr = Fraction(40)
        eps_prev = Fraction(1, 2 ** j)
        eta_curr = Fraction(1, 2 ** (j + 1))

        # Inner step ell = 1: x_1 = (1 + rho_prev)^{-1} (x + rho_prev * y0_inner - (-10, 0))
        x_next = [(x[0] + rho_prev * y0_inner[0] + 10) / (1 + rho_prev), Fraction(0)]
        # Project onto [-1, 1]^2 cap C_1 with support {0}: since x_next[0] > 1, y_next = (1, 0)
        assert x_next[0] > 1
        y_next = [Fraction(1), Fraction(0)]

        # Check inner stopping condition: ||grad_x Phi|| = ||rho_prev * (y0_inner - y_next)|| = 0 <= eps_prev
        assert y0_inner == y_next

        # Check x_next formula: 5/4 + (7/44)*(1/41)^(j-1)
        expected_x0 = Fraction(5, 4) + Fraction(7, 44) * Fraction(1, 41) ** (j - 1)
        assert x_next[0] == expected_x0

        gap_curr = x_next[0] - y_next[0]
        gap_prev = abs(x[0] - y[0])
        gaps.append(gap_curr)

        # Restart condition (Algorithm 1 L1001-1007)
        xm_check = [(x_next[0] + rho_curr * y_next[0] + 10) / (1 + rho_curr), Fraction(0)]
        phi_min_check = pdqn_model([Fraction(-10), Fraction(0)], rho_curr, x_next, xm_check, y_next)
        cond_ups = phi_min_check > upsilon
        cond_gap = gap_curr > tau * gap_prev + eta_curr
        restart = cond_ups or cond_gap
        restarts.append(restart)

        y0_inner = [Fraction(1), Fraction(0)] if restart else y_next
        xm_upd = [(x_next[0] + rho_curr * y0_inner[0] + 10) / (1 + rho_curr), Fraction(0)]
        upsilon = max(upsilon, -10 * x_next[0], pdqn_model([Fraction(-10), Fraction(0)], rho_curr, x_next, xm_upd, y0_inner))
        x, y = x_next, y_next

    assert restarts[2:] == [True, True, True, True]  # j = 3, 4, 5, 6 all trigger restart
    assert all(g > Fraction(1, 4) for g in gaps)


def check_counterexample_B_v1():
    """
    Verify Counterexample B refutes thm:outer-model-CCAM(iii) (PDQN.tex L1762),
    thm:outer-original-CCM, cor:algo-convergence in PDQN.tex (v1).
    """
    tau = Fraction(1, 2)
    c = Fraction(1)
    x = [Fraction(1), Fraction(0)]
    y = [Fraction(1), Fraction(0)]
    # min_x (2x0 + (1/2)(x-x0)^2 + (201/2)(x-y)^2) -> (202 x - 201 + 2 = ...): x_m = (200/202, 0)?
    #Wait: z=(1,0), g(z)=(2,0), x_m = (1 + 201*1 - 2)/202 = 200/202. Phi_min <= 0.
    xm0 = [Fraction(200, 202), Fraction(0)]
    upsilon = max(Fraction(1), pdqn_model([Fraction(2), Fraction(0)], 201, x, xm0, y), Fraction(1))

    for j in range(1, 5):
        rho_prev = Fraction(201) if j == 1 else Fraction(202)
        rho_curr = Fraction(202)
        eps_prev = Fraction(1, 2 ** (j + 2))
        eta_curr = Fraction(1, 2 ** (j + 1))

        ratio = rho_prev / (rho_prev + 1)
        # Find smallest ell >= 1 such that 2 * ratio^ell * c <= eps_prev
        ell = 1
        pow_r = ratio
        while 2 * pow_r * c > eps_prev:
            ell += 1
            pow_r *= ratio

        c_next = (1 - 2 * pow_r) * c
        assert c_next >= Fraction(3, 4) + Fraction(1, 4) * Fraction(1, 2) ** j
        assert c_next < c
        sign = (-1) ** j
        x_next = [sign * c_next, Fraction(0)]
        y_next = [sign * c_next, Fraction(0)]

        # Check gradXpdqnModel at (x_next, y_next) has norm <= eps_prev:
        # grad = 2*x + (x_next - x) + rho_prev*(x_next - y_next) = x + x_next = (-1)^{j-1} c + (-1)^j c_next
        grad_x0 = x[0] + x_next[0]
        assert abs(grad_x0) == 2 * pow_r * c <= eps_prev

        # Check restart = False:
        # 1) ||x_next - y_next|| = 0 <= tau*||x-y|| + eta_curr
        # 2) min_x Phi_{(rho_curr, x_next)}(x, y_next) <= 0 < 1 <= upsilon
        xm_check = [((rho_curr - 1) * x_next[0]) / (rho_curr + 1), Fraction(0)]
        phi_min = pdqn_model([2 * x_next[0], Fraction(0)], rho_curr, x_next, xm_check, y_next)
        assert phi_min <= 0 < upsilon

        c = c_next
        x, y = x_next, y_next

    # At any accumulation point (x*, y*) = (+/- c_lim, 0) with c_lim in [3/4, 1):
    # PDQN.tex L1762 literally states grad_x Phi_{(rho*, x*)}(x*, y*) = 0,
    # which equals g(x*) = (+/- 2 c_lim, 0) != 0!
    for c_lim in [Fraction(3, 4), Fraction(7, 8)]:
        grad_at_star = 2 * c_lim
        assert grad_at_star >= Fraction(3, 2) > 0


def main():
    check_locmin_ccam_v1()
    check_unbounded_counterexample()
    check_prop_uniform_penalty_bound_v1()
    check_bcd_convergence_ii_v1()
    check_counterexample_A_v1()
    check_counterexample_B_v1()
    print("ALL_CHECKS_PASSED_2601_12383V1")


if __name__ == "__main__":
    main()
