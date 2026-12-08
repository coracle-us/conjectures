#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2605.13434 directly from arxiv_asgd.tex (zero floats)."""

from fractions import Fraction


def build_cyclic_schedule(taus):
    """
    Build one steady-state cycle of Algorithm 2 (L452-505, L1643):
    Harmonic periods tau_i; cycle duration T_cycle = max(taus).
    In ascending order of worker index at each arrival time t, list worker deliveries.
    """
    tau_max = max(taus)
    events = []
    for i, tau_i in enumerate(taus):
        assert tau_max % tau_i == 0
        count = tau_max // tau_i
        for m in range(1, count + 1):
            events.append((m * tau_i, i))
    events.sort()  # ascending time, tie-broken by ascending worker index i
    return [i for _, i in events]


def steady_delays(sched):
    """
    For each slot k in 0..K-1 of periodic schedule sched, count the number of updates
    applied between worker sched[k]'s previous delivery (when it started this grad)
    and slot k.
    """
    K = len(sched)
    delays = []
    for k in range(K):
        w = sched[k]
        # Scan backwards in periodic schedule to find previous occurrence of w
        step = 1
        while sched[(k - step) % K] != w:
            step += 1
        delays.append(step - 1)
    return delays


def check_tau(taus):
    n = len(taus)
    tau_max = max(taus)
    inv_sum = sum(Fraction(1, t) for t in taus)
    tau_H = Fraction(n) / inv_sum

    sched = build_cyclic_schedule(taus)
    delays = steady_delays(sched)

    # Check repaired identity: average delay for worker i equals tau_i * n / tau_H - 1
    for i, tau_i in enumerate(taus):
        d_i = [delays[k] for k in range(len(sched)) if sched[k] == i]
        avg_d = Fraction(sum(d_i), len(d_i))
        assert avg_d == Fraction(tau_i * n) / tau_H - 1
    return sched, delays, tau_max, tau_H


def main():
    # 1. Witness tau = [1, 2]
    sched12, del12, tmax12, tH12 = check_tau([1, 2])
    assert sched12 == [0, 0, 1]
    assert del12 == [1, 0, 2]
    # Worker 0 delays are {1, 0} (nonconstant), NOT 1 * 2 / (4/3) - 1 = 1/2!
    assert tH12 == Fraction(4, 3)
    w0_delays = [del12[k] for k in range(3) if sched12[k] == 0]
    assert len(set(w0_delays)) == 2
    gamma_0 = sum(Fraction(1, 1 + d) for d in w0_delays)
    claimed_gamma_0 = Fraction(tmax12) * tH12 / (2 * 1)
    assert gamma_0 == Fraction(3, 2) and claimed_gamma_0 == Fraction(4, 3) and gamma_0 != claimed_gamma_0

    alpha_DA = sum(Fraction(1, 1 + d) for d in del12)
    claimed_alpha_DA = Fraction(tmax12) * tH12 / 2 * (Fraction(1, 1) + Fraction(1, 4))
    assert alpha_DA == Fraction(11, 6) and claimed_alpha_DA == Fraction(5, 3) and alpha_DA != claimed_alpha_DA

    A_DA = sum(Fraction(1, 1 + d) ** 2 for d in del12)
    claimed_A_DA = Fraction(tmax12) * (tH12 ** 2) / 4 * (Fraction(1, 1) + Fraction(1, 8))
    assert A_DA == Fraction(49, 36) and claimed_A_DA == Fraction(1) and A_DA != claimed_A_DA

    # 2. Witness tau = [1, 100]
    sched100, del100, tmax100, tH100 = check_tau([1, 100])
    assert tH100 == Fraction(200, 101)
    w0_del100 = [del100[k] for k in range(len(sched100)) if sched100[k] == 0]
    assert w0_del100.count(0) == 99 and w0_del100.count(1) == 1
    w1_del100 = [del100[k] for k in range(len(sched100)) if sched100[k] == 1]
    assert w1_del100 == [100]
    gamma0_100 = sum(Fraction(1, 1 + d) for d in w0_del100)
    claimed0_100 = Fraction(tmax100) * tH100 / 2
    assert gamma0_100 == Fraction(199, 2) and claimed0_100 == Fraction(10000, 101)
    assert gamma0_100 != claimed0_100

    # 3. Section 7 necessity counterexample (L1546-1577)
    x0, gamma, c = Fraction(0), Fraction(1, 2), Fraction(5)
    # Schedule [0, 0, 1] with gamma_0 = gamma, gamma_1 = 2*gamma
    x1_step = x0 - gamma * (x0 - c)
    x2_step = x1_step - gamma * (x1_step - c)
    x3_step = x2_step - 2 * gamma * (x0 + c)
    assert x3_step == x0 * (1 - 4 * gamma + gamma ** 2) - (gamma ** 2) * c
    assert abs(x3_step) == Fraction(5, 4) > 1

    print("ALL_CHECKS_PASSED_2605_13434")


if __name__ == "__main__":
    main()
