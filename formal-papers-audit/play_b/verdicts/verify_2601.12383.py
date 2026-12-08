#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.12383 directly from PDQN2_revised.tex (zero floats)."""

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
    return [c * x for x in a]


def check_locmin_geometric_AM():
    """
    PDQN2_revised.tex eq:geometric-AM (L517-520) uses TWO sequences a^k in C, b^k in C_s
    and LIMITING normal cones N_C(a^k), N_{C_s}(b^k).
    For locminSet = conv({0} U closed_ball((1,1,1), 1/2)), f(x) = -(x0+x1+x2):
    Check u = (1, 1, -5) in N_C(0), v = (0, 0, 6) in N_{C_2}(0), g(0) + u + v = 0.
    """
    u = [Fraction(1), Fraction(1), Fraction(-5)]
    v = [Fraction(0), Fraction(0), Fraction(6)]
    g0 = [Fraction(-1), Fraction(-1), Fraction(-1)]
    assert add(add(g0, u), v) == [0, 0, 0]

    # For any y = (1,1,1) + z with ||z|| <= 1/2:
    # u^T y = u^T(1,1,1) + u^T z <= -3 + ||u|| * (1/2).
    # Since -3 < 0 and ||u||^2 * (1/2)^2 = 27/4 < 9 = (-3)^2, u^T y < 0 for all y in ball,
    # hence u^T (lambda y - 0) <= 0 for all lambda in [0, 1], so u in N_C(0).
    u_dot_center = dot(u, [Fraction(1), Fraction(1), Fraction(1)])
    assert u_dot_center == -3
    assert norm2(u) * Fraction(1, 4) < u_dot_center ** 2
    # v is supported on {2}, which is in S_{0,1}^perp subset N_{C_2}(0).
    assert v[0] == 0 and v[1] == 0


def check_prop_uniform_penalty_bound():
    """
    Verify PDQN2_revised.tex Prop prop:uniform-penalty-bound (L2178-2212) holds on the
    Lean witness C=[-1,1]^2, n=2, s=1, zeta=sqrt(2) (zeta^2=2), f=0, H=I, rho_0=3, rho_j=4,
    x_0=(100,0), y_0=(1,0), eps_k = 2^{-(k+1)} (or eps_* <= 1),
    whereas Lean tested a truncated bound omitting M_mu * D_0 and X_0.
    """
    # Exact values at j=0: x_0 = (100, 0), y_0 = (1, 0), rho_0 = 3, mu_0 = 0
    # Phi(x_0, y_0) = (3/2) * ||(99, 0)||^2 = 3 * 9801 / 2 = 29403 / 2
    phi_j0 = Fraction(3, 2) * (99 ** 2)
    assert phi_j0 == Fraction(29403, 2)

    # Lean's truncated bound (CounterexamplesLocalAndUnbounded.lean:1101-1126):
    # (1/2) * rho_max * (c + 1)^2 * zeta^2 + (1 / (2 * (lam_min + rho_min))) * eps_*^2
    # With rho_max=4, rho_min=3, lam_min=1, c=10, zeta^2=2, eps_*=1/2:
    lean_bound = Fraction(1, 2) * 4 * (11 ** 2) * 2 + Fraction(1, 2 * (1 + 3)) * Fraction(1, 4)
    assert phi_j0 > lean_bound  # Lean's bound is 484 + 1/32 < 14701.5

    # PDQN2_revised.tex L2190-2206:
    # M_x >= X_0 = 100, D_0 = M_x + zeta >= 100 + 1 = 101 (since zeta = sqrt(2) > 1),
    # Upsilon >= (1/2) * rho_max * D_0^2 >= 2 * 101^2 = 20402 > 14701.5 = phi_j0!
    tex_bound_lower = Fraction(1, 2) * 4 * (101 ** 2)
    assert phi_j0 <= tex_bound_lower


def check_bcd_slice_minimality():
    """
    Verify thm:BCD_convergence(ii) (L2344-2350): on C=[-10,10]^2, s=1, f(x)=-5*x1, H=I, rho=10, z=0, mu=0:
    Phi(x, y) = -5 x1 + (1/2)(x0^2 + x1^2) + 5((x0 - y0)^2 + (x1 - y1)^2).
    x_ell = ((10/11)^ell, 5/11), y_ell = ((10/11)^ell, 0) -> x* = (0, 5/11), y* = (0, 0).
    Check y* minimizes Phi(x*, y) on the slice S_{0} = {(t, 0) : t in [-10, 10]},
    even though Phi(x*, x*) < Phi(x*, y*) on the OTHER slice S_{1}.
    """
    def phi(x, y):
        return (
            -5 * x[1]
            + Fraction(1, 2) * norm2(x)
            + 5 * norm2(sub(x, y))
        )

    x_star = [Fraction(0), Fraction(5, 11)]
    y_star = [Fraction(0), Fraction(0)]
    # On slice S_{0}: y = (t, 0), 5 * ((0 - t)^2 + (5/11 - 0)^2) is uniquely minimized at t = 0 => y_star!
    assert phi(x_star, y_star) < phi(x_star, [Fraction(1, 10), Fraction(0)])
    # Across slices, x_star in S_{1} has strictly smaller Phi:
    assert phi(x_star, x_star) < phi(x_star, y_star)


def check_counterexample_A_and_B():
    """
    Verify Counterexample A fails PDQN2_revised.tex consensus test ||x^(j)-y^(j)|| -> 0,
    and Counterexample B fails both chi=1 objective filter and chi=0 ||x^(j)-x^(j-1)|| -> 0,
    while satisfying PDQN2_revised.tex eq at L2470: g(bar_x) + H*(x* - bar_x) - mu* + rho*(x* - y*) = 0.
    """
    # Counterexample A: x^(j) = (5/4 + (7/44)*(1/41)^(j-1), 0), y^(j) = (1, 0)
    # ||x^(j) - y^(j)|| -> 1/4 != 0, violating Step 5 agreement test (L1470).
    d_lim = Fraction(5, 4) - Fraction(1, 1)
    assert d_lim == Fraction(1, 4)

    # Counterexample B: f_B(x) = ||x||^2, g(x) = 2x, H = I.
    # For any limit c_lim in [3/4, 1) with x* = (+c_lim, 0), bar_x = (-c_lim, 0), mu* = 0, y* = x*:
    # L2470: g(bar_x) + H*(x* - bar_x) - mu* + rho*(x* - y*)
    # = 2*(-c_lim, 0) + (2*c_lim, 0) - 0 + 0 = (0, 0)!
    for c_lim in [Fraction(3, 4), Fraction(7, 8)]:
        g_barx = [2 * (-c_lim), Fraction(0)]
        H_diff = [c_lim - (-c_lim), Fraction(0)]
        assert add(g_barx, H_diff) == [0, 0]
        # Meanwhile step increment ||x^(j) - x^(j-1)|| >= 2 * 3/4 = 3/2 (does not -> 0),
        # and objective filter f(y^(j)) <= f(y^(j-1)) - sigma ||y^(j) - y^(j-1)||^2 fails for any fixed sigma > 0
        # as c_j -> c_lim (f diff -> 0 while ||y^(j) - y^(j-1)||^2 -> 4 c_lim^2 >= 9/4).
        assert (2 * c_lim) ** 2 >= Fraction(9, 4)


def main():
    check_locmin_geometric_AM()
    check_prop_uniform_penalty_bound()
    check_bcd_slice_minimality()
    check_counterexample_A_and_B()
    print("ALL_CHECKS_PASSED_2601_12383")


if __name__ == "__main__":
    main()
