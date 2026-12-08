#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2602.21429 directly from main.tex (zero floats)."""

from fractions import Fraction


def ln_rational_lower_bound(x, terms=10):
    """
    Rigorous rational lower bound for ln(x) for rational x > 1 using the positive-term series:
      ln(x) = 2 * sum_{k>=0} (1/(2k+1)) * ((x-1)/(x+1))^(2k+1).
    """
    assert x > 1
    z = (x - 1) / (x + 1)
    total = Fraction(0)
    z_pow = z
    z2 = z * z
    for k in range(terms):
        total += z_pow / (2 * k + 1)
        z_pow *= z2
    return 2 * total


def algo1_qp_step_1d(x1, xi1):
    """
    Exact transcription of Algorithm 1 (main.tex L457-490) in 1D for:
      T=1, K=1, dt=1, t1=1, f_theta=0, g=1, h(y)=y, alpha=1/2,
      eps(x_K, t) = (max(0, -x_K) + 1/10) * t, d_eps/dt = max(0, -x_K) + 1/10.
    Constraint (L101-104):
      h_tilde + 1 * (-(0 + u1) * 1 + xi1) - (d_eps/dt) * 1 >= (1 - 1/2) * h_tilde
    Minimizes (1/2) u1^2, so u1* = min(0, rhs_deficit) if normal=1 (here a = -1):
      -u1 >= (1/2)*h_tilde - h_tilde - xi1 + d_eps/dt  =>  u1 <= h_tilde/2 + xi1 - d_eps/dt.
    """
    init_viol = max(Fraction(0), -x1)
    h_tilde = x1 + init_viol + Fraction(1, 10)  # = max(x1, 0) + 1/10
    deps_dt = init_viol + Fraction(1, 10)
    # Inequality: h_tilde - u1 + xi1 - deps_dt >= (1/2) * h_tilde
    # <=> u1 <= (1/2)*h_tilde + xi1 - deps_dt
    upper = Fraction(1, 2) * h_tilde + xi1 - deps_dt
    u1_star = min(Fraction(0), upper)
    x0 = x1 - u1_star + xi1
    return u1_star, x0, h_tilde


def main():
    # 1. Verify smooth counterexample (not_thm_discrete_kl_smooth)
    # n=1, K=1, T=1, dt=1, f_theta=0, g=1, u(x, xi, t) = (9/10)*(x + xi)
    # x1 ~ N(0,1), xi1 ~ N(0,1) independent => E[x1^2]=1, E[xi1^2]=1, E[x1*xi1]=0
    E_sum_sq = Fraction(1) + Fraction(1)  # E[(x1 + xi1)^2] = 2
    rhs_kl_bound = Fraction(1, 2) * (Fraction(9, 10) ** 2) * E_sum_sq
    assert rhs_kl_bound == Fraction(81, 100)

    # Unconstrained variance: Var(x1 + xi1) = 2
    var_p0 = Fraction(2)
    # Safe variance: x0 = x1 - (9/10)(x1 + xi1) + xi1 = (1/10)(x1 + xi1) => Var = 2/100 = 1/50
    var_psafe = Fraction(1, 50)
    assert var_psafe / var_p0 == Fraction(1, 100)

    # Exact KL(N(0, var_psafe) || N(0, var_p0)) = (1/2)*(var_psafe/var_p0 - 1 + ln(var_p0/var_psafe))
    ln100_lb = ln_rational_lower_bound(Fraction(100), terms=25)
    kl_lb = Fraction(1, 2) * (Fraction(1, 100) - 1 + ln100_lb)
    assert kl_lb > Fraction(301, 200)
    assert kl_lb > rhs_kl_bound

    # 2. Verify Algorithm 1 QP witness (not_thm_discrete_kl_algorithm1_qp)
    # Whenever x1 < 0 and xi1 < 0: h_tilde = 1/10, deps_dt = -x1 + 1/10,
    # upper = 1/20 + xi1 + x1 - 1/10 = x1 + xi1 - 1/20 < 0,
    # so u1* = x1 + xi1 - 1/20, and x0 = x1 - (x1 + xi1 - 1/20) + xi1 = 1/20!
    for x1_num in [-1, -2, -5, -100]:
        for xi1_num in [-1, -3, -7]:
            x1 = Fraction(x1_num, 10)
            xi1 = Fraction(xi1_num, 10)
            u1, x0, h_tilde = algo1_qp_step_1d(x1, xi1)
            assert u1 == x1 + xi1 - Fraction(1, 20)
            assert x0 == Fraction(1, 20)
            assert x0 >= 0  # safe set h(x0) >= 0 holds

    # Check linear growth bound for all signs (so E[u1*^2] < infinity under Gaussian pT x N(0,1))
    for x1_num in [-5, 0, 5]:
        for xi1_num in [-5, 0, 5]:
            x1 = Fraction(x1_num, 2)
            xi1 = Fraction(xi1_num, 2)
            u1, x0, _ = algo1_qp_step_1d(x1, xi1)
            assert abs(u1) <= abs(x1) + abs(xi1) + Fraction(1, 10)
            # Also verify exact discrete CBF condition holds at x0:
            # h(x0) + eps(x1, 0) = x0 >= (1 - 1/2) * h_tilde(x1, 1)
            assert x0 >= Fraction(1, 2) * (x1 + max(Fraction(0), -x1) + Fraction(1, 10))

    print("ALL_CHECKS_PASSED_2602_21429")


if __name__ == "__main__":
    main()
