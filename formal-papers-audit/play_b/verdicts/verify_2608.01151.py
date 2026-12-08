#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2608.01151 directly from Spec Sheet definitions (zero floats)."""

from fractions import Fraction


def aug_step_det(dyn_fn, safe_bounds, gamma, s, u):
    """
    Exact augmented dynamics F(s, u, d=0) from root.tex L159-171:
      s = (x, xi, psi, phi) with xi, psi in {0, 1}.
      x' = f(x, u, 0)
      xi' = xi * 1_{x' in X}
      psi' = xi - xi'
      phi' = gamma * phi
    """
    x, xi, psi, phi = s
    lo, hi = safe_bounds
    x_next = dyn_fn(x, u)
    in_safe = 1 if (lo <= x_next <= hi) else 0
    xi_next = xi * in_safe
    psi_next = xi - xi_next
    phi_next = gamma * phi
    return (x_next, xi_next, psi_next, phi_next)


def dp_iter_det(dyn_fn, cost_fn, safe_bounds, input_candidates_fn, gamma, h, s, lam):
    """
    Exact finite-horizon DP iteration J_h(s, lam) for deterministic Dirac(0) disturbance
    from root.tex eq:dp1-eq:dp2 (L335-342).
    """
    if h == 0:
        return Fraction(0)
    x, xi, psi, phi = s
    vals = []
    for u in input_candidates_fn(s):
        s_next = aug_step_det(dyn_fn, safe_bounds, gamma, s, u)
        val = phi * cost_fn(x, u) + lam * psi + dp_iter_det(
            dyn_fn, cost_fn, safe_bounds, input_candidates_fn, gamma, h - 1, s_next, lam
        )
        vals.append(val)
    return min(vals)


def check_prop2_doubling_discontinuity():
    """
    Prop. 2 (root.tex L360-362): continuity of J_h over bar{S} x R_{>=0}.
    Witness: doublingOCP: x_{t+1} = 2*x_t, l == 0, X = U = [-1, 1], gamma=1/2, eps=1/2,
             barX = (-1/2, 1/2), lam = 1, h = 3.
    """
    safe_bounds = (Fraction(-1), Fraction(1))
    gamma = Fraction(1, 2)
    lam = Fraction(1)
    dyn = lambda x, u: 2 * x
    cost = lambda x, u: Fraction(0)
    cands = lambda s: [Fraction(0)]  # cost and dynamics are independent of u in [-1, 1]

    # Verify Assumption 3 on barX = (-1/2, 1/2): for every x in barX, |2x| < 1 so 2x not in {-1, 1}.
    x0 = Fraction(1, 4)
    assert Fraction(-1, 2) < x0 < Fraction(1, 2)
    assert abs(2 * x0) < 1

    s0 = (x0, 1, 0, Fraction(1))
    # For h = 0, 1, 2, J_h(s0, 1) = 0; and for h = 3, J_3(s0, 1) = 0 because 4 * (1/4) = 1 in [-1, 1].
    for h in range(0, 4):
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h, s0, lam) == Fraction(0)

    # Sequence x_k = 1/4 + 1/2^(k+3) in (-1/2, 1/2) converging to x0 = 1/4:
    for k in range(0, 12):
        delta = Fraction(1, 2 ** (k + 3))
        assert Fraction(0) < delta < Fraction(1, 4)
        xk = x0 + delta
        assert Fraction(-1, 2) < xk < Fraction(1, 2)
        assert abs(2 * xk) < 1  # Assumption 3 satisfied at xk
        sk = (xk, 1, 0, Fraction(1))
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, 2, sk, lam) == Fraction(0)
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, 3, sk, lam) == Fraction(1)


def check_prop5_nonuniform_tail_and_discontinuity():
    """
    Prop. 5 (root.tex L532-534): uniform convergence J_h -> J and continuity of J over bar{S} x [0, lam_max].
    Witness: doublingOCP with barX = {x in (-1, 1) : forall k, |x| != (1/2)^k},
             x_h = (3/4) * (1/2)^h, lam = 1.
    """
    safe_bounds = (Fraction(-1), Fraction(1))
    gamma = Fraction(1, 2)
    lam = Fraction(1)
    dyn = lambda x, u: 2 * x
    cost = lambda x, u: Fraction(0)
    cands = lambda s: [Fraction(0)]

    # At x = 0 in barX: x_t = 0 in [-1, 1] for all t, so J_h((0, 1, 0, 1), 1) = 0 for all h, hence J = 0.
    s_zero = (Fraction(0), 1, 0, Fraction(1))
    for h in range(0, 15):
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h, s_zero, lam) == Fraction(0)

    # For every h >= 1, x_h = (3/4) * (1/2)^h:
    for h in range(1, 13):
        xh = Fraction(3, 4) * (Fraction(1, 2) ** h)
        assert abs(xh) < 1
        # Check |xh| != (1/2)^k for all k (3 is odd, 4*2^h is power of 2):
        # 3 / (4 * 2^h) = 1 / 2^k <=> 3 * 2^k = 2^(h+2), impossible by unique factorization!
        assert xh.numerator == 3 and (xh.denominator & (xh.denominator - 1)) == 0
        # Also |2*xh| = (3/2) * (1/2)^h <= 3/4 < 1, so 2*xh not in dX = {-1, 1} (Assumption 3).
        assert abs(2 * xh) < 1

        sh = (xh, 1, 0, Fraction(1))
        # J_h(sh, 1) = 0 because x_t <= 3/4 < 1 for t = 0..h
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h, sh, lam) == Fraction(0)
        # J_{h+1}(sh, 1) = 0? Wait: at t=h, x_h_step = 2^h * x_h = 3/4 in [-1,1]; at t=h+1, 2^{h+1}*x_h = 3/2 > 1,
        # so psi_{h+1} = 1 enters at depth h+1, which is summed in J_{h+2}(sh, 1) = 1 (and J(sh, 1) = 1)!
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h + 1, sh, lam) == Fraction(0)
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h + 2, sh, lam) == Fraction(1)
        assert dp_iter_det(dyn, cost, safe_bounds, cands, gamma, h + 5, sh, lam) == Fraction(1)
        # Hence tau_h >= |J(sh, 1) - J_h(sh, 1)| = 1 for all h >= 1, and J(sh, 1) = 1 != 0 = J(s_zero, 1)!


def check_prop4_nonunique_opt_infeasible():
    """
    Prop. 4 (root.tex L476-479): feasibility of greedy policy pi* in eq:optimal_policy.
    Witness: nonuniqueOptOCP: x_{t+1} = 2*u_t, X = U = [-1, 1],
             ell(x, u) = max(0, 1 - |u|), gamma = 1/2, eps = 1/2, s0 = (0, 1, 0, 1).
    """
    gamma = Fraction(1, 2)
    eps = Fraction(1, 2)

    def stage_cost(u):
        return max(Fraction(0), Fraction(1) - abs(u))

    # Safe policy u = 1/2: x_t in {-1, 0, 1} subset [-1, 1], cost = sum_{t>=0} (1/2)^t * (1/2) = 1, risk = 0.
    u_safe = Fraction(1, 2)
    assert abs(u_safe) <= 1 and abs(2 * u_safe) <= 1
    assert stage_cost(u_safe) == Fraction(1, 2)
    cost_safe = Fraction(1, 2) / (1 - gamma)
    risk_safe = Fraction(0)
    assert cost_safe == Fraction(1)
    assert risk_safe <= eps  # s0 is feasible!

    # Unsafe policy u = 1: x_1 = 2 not in [-1, 1], stage cost = 0 everywhere, risk = 1.
    u_unsafe = Fraction(1)
    assert abs(u_unsafe) <= 1 and abs(2 * u_unsafe) > 1
    assert stage_cost(u_unsafe) == Fraction(0)
    cost_unsafe = Fraction(0)
    risk_unsafe = Fraction(1)

    # Dual function d(lam) = min(1 - lam/2, lam/2) = 1/2 - |lam - 1|/2 for lam >= 0:
    # Unique maximizer is lam* = 1 with d(1) = 1/2.
    def dual_fn(lam):
        return min(cost_safe + lam * (risk_safe - eps), cost_unsafe + lam * (risk_unsafe - eps))

    for num in range(0, 21):
        lam = Fraction(num, 10)
        assert dual_fn(lam) == Fraction(1, 2) - abs(lam - 1) / 2
        if lam != 1:
            assert dual_fn(lam) < dual_fn(Fraction(1))

    # Simulate exact dual-ascent iterates (eq:primal_update - eq:dual_update) with alpha_k = 1/(k+1):
    lam_k = Fraction(0)
    for k in range(250):
        alpha_k = Fraction(1, k + 1)
        # Inner minimization: L_safe = 1 - lam_k/2 vs L_unsafe = lam_k/2
        if lam_k < 1:
            risk_k = risk_unsafe
        elif lam_k > 1:
            risk_k = risk_safe
        else:
            risk_k = risk_unsafe
        lam_k = max(Fraction(0), lam_k + alpha_k * (risk_k - eps))
    # After 250 steps, |lam_k - 1| <= alpha_249 / 2 = 1/500:
    assert abs(lam_k - 1) <= Fraction(1, 100)

    # Check exact Bellman values J(s, lam*=1) from eq:J_explicit (root.tex L592-606):
    # - If xi = 0: W*(x, phi) = 0 (since u=1 gives 0 stage cost forever), so J((x, 0, psi, phi), 1) = psi.
    # - If (xi, psi) = (1, 0):
    #     u in [-1/2, 1/2] stays safe => inf cost = phi*(1/2) + (gamma*phi) = phi (attained at u = 1/2)
    #     |u| > 1/2 leaves X => min value = phi*0 + J((2u, 0, 1, phi/2), 1) = 1 (attained at u = 1)
    #   So J((x, 1, 0, phi), 1) = min(phi, 1) = phi (since phi in [0, 1]).
    def J_exact(s):
        x, xi, psi, phi = s
        if xi == 0:
            return Fraction(psi)
        return phi

    # Check Bellman optimality (eq:optimal_policy) of nonuniqueOptBadPolicyMap:
    #   pi*(s) = 1 if (phi == 1 or xi == 0) else 1/2
    def pi_star(s):
        x, xi, psi, phi = s
        return u_unsafe if (phi == 1 or xi == 0) else u_safe

    def q_val(s, u):
        x, xi, psi, phi = s
        s_next = aug_step_det(lambda _x, _u: 2 * _u, (Fraction(-1), Fraction(1)), gamma, s, u)
        return phi * stage_cost(u) + Fraction(1) * psi + J_exact(s_next)

    test_states = [
        (Fraction(0), 1, 0, Fraction(1)),
        (Fraction(0), 1, 0, Fraction(1, 2)),
        (Fraction(1), 1, 0, Fraction(1, 4)),
        (Fraction(2), 0, 1, Fraction(1, 2)),
        (Fraction(2), 0, 0, Fraction(1, 4)),
    ]
    for s in test_states:
        u_chosen = pi_star(s)
        val_chosen = q_val(s, u_chosen)
        for u_cand in [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
            assert val_chosen <= q_val(s, u_cand)

    # Trace trajectory under pi_star from s0 = (0, 1, 0, 1):
    s = (Fraction(0), 1, 0, Fraction(1))
    total_cost = Fraction(0)
    total_risk = Fraction(0)
    for _t in range(10):
        u = pi_star(s)
        total_cost += s[3] * stage_cost(u)
        total_risk += s[2]
        s = aug_step_det(lambda _x, _u: 2 * _u, (Fraction(-1), Fraction(1)), gamma, s, u)
    # After t=0: u_0 = 1 => x_1 = 2 not in [-1, 1] => xi_1 = 0, psi_1 = 1, thereafter xi_t = 0, psi_t = 0, u_t = 1.
    assert total_cost == Fraction(0)
    assert total_risk == Fraction(1)
    assert total_risk > eps  # pi_star is INFEASIBLE!


def check_init_false_xi_psi():
    """
    Initialization erratum (root.tex L186, L244 vs L170):
      resetUnitOCP: x_{t+1} = 0, X = U = [-1, 1], eps = 1/2, x0 = 2 not in X.
    """
    safe_bounds = (Fraction(-1), Fraction(1))
    gamma = Fraction(1, 2)
    eps = Fraction(1, 2)
    dyn = lambda x, u: Fraction(0)
    x0 = Fraction(2)
    assert not (safe_bounds[0] <= x0 <= safe_bounds[1])

    # True initialization from L170: s0_true = (x0, 0, 1, 1) => risk = 1 > eps
    s0_true = (x0, 0, 1, Fraction(1))
    risk_true = Fraction(s0_true[2])
    s_curr = s0_true
    for _ in range(5):
        s_curr = aug_step_det(dyn, safe_bounds, gamma, s_curr, Fraction(0))
        risk_true += s_curr[2]
    assert risk_true == Fraction(1) > eps

    # Erroneous initialization from L186/L244: s0_bad = (x0, 1, 0, 1) => risk = 0 != 1
    s0_bad = (x0, 1, 0, Fraction(1))
    risk_bad = Fraction(s0_bad[2])
    s_curr = s0_bad
    for _ in range(5):
        s_curr = aug_step_det(dyn, safe_bounds, gamma, s_curr, Fraction(0))
        risk_bad += s_curr[2]
    assert risk_bad == Fraction(0) != risk_true


def main():
    check_prop2_doubling_discontinuity()
    check_prop5_nonuniform_tail_and_discontinuity()
    check_prop4_nonunique_opt_infeasible()
    check_init_false_xi_psi()
    print("ALL_CHECKS_PASSED_2608_01151")


if __name__ == "__main__":
    main()
