#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2602.05953 (ZERO floats, zero repo code reuse).
Derived directly from formal-papers-audit/play_b/specs/2602.05953.md and corr-main.tex.
"""

from fractions import Fraction
from itertools import product


def manhattan(u, v):
    return abs(u[0] - v[0]) + abs(u[1] - v[1])


def opt_cost(fac_locs, fac_caps, req_locs):
    """Exact offline optimal cost via DP over remaining capacities (exact integer)."""
    n = len(req_locs)
    k = len(fac_locs)
    memo = {}

    def dp(idx, caps):
        if idx == n:
            return 0
        key = (idx, caps)
        if key in memo:
            return memo[key]
        best = None
        u = req_locs[idx]
        for f in range(k):
            if caps[f] > 0:
                new_caps = list(caps)
                new_caps[f] -= 1
                cost = manhattan(u, fac_locs[f]) + dp(idx + 1, tuple(new_caps))
                if best is None or cost < best:
                    best = cost
        memo[key] = best
        return best

    res = dp(0, tuple(fac_caps))
    assert res is not None, "Infeasible request sequence"
    return res


def bmcf_batches(timed_reqs, B, tau, flush_end=True):
    """Exact Algorithm 1 (corr-main.tex L320-336) batch buffering."""
    batches = []
    q = []
    for u, t in timed_reqs:
        q.append((u, t))
        oldest = min(tp for _, tp in q)
        if len(q) >= B or t - oldest >= tau:
            batches.append([loc for loc, _ in q])
            q = []
    if flush_end and q:
        batches.append([loc for loc, _ in q])
    return batches


def bmcf_cost(fac_locs, fac_caps, batches):
    """Run BMCF: for each batch, solve exact within-batch min-cost assignment and update caps.
    Returns the set of all possible total costs across optimal tie-breaks inside batches.
    """
    k = len(fac_locs)

    def min_batch_assignments(caps, batch):
        """Returns (min_cost, set_of_resulting_cap_tuples)."""
        m = len(batch)
        best_cost = None
        best_caps = set()
        for choice in product(range(k), repeat=m):
            used = [0] * k
            ok = True
            for f in choice:
                used[f] += 1
                if used[f] > caps[f]:
                    ok = False
                    break
            if not ok:
                continue
            c = sum(manhattan(batch[i], fac_locs[choice[i]]) for i in range(m))
            nc = tuple(caps[f] - used[f] for f in range(k))
            if best_cost is None or c < best_cost:
                best_cost = c
                best_caps = {nc}
            elif c == best_cost:
                best_caps.add(nc)
        assert best_cost is not None
        return best_cost, best_caps

    states = {tuple(fac_caps): {0}}
    for batch in batches:
        next_states = {}
        for caps, costs in states.items():
            bc, ncaps_set = min_batch_assignments(caps, batch)
            for nc in ncaps_set:
                s = next_states.setdefault(nc, set())
                for c in costs:
                    s.add(c + bc)
        states = next_states

    all_costs = set()
    for costs in states.values():
        all_costs |= costs
    return all_costs


def verify_worked_example():
    # corr-main.tex L366-410: 3x3 grid, f_A=(1,1) cap 2, f_B=(3,3) cap 1
    fac_locs = [(1, 1), (3, 3)]
    fac_caps = [2, 1]
    batch = [(1, 2), (2, 2), (3, 2)]
    costs = bmcf_cost(fac_locs, fac_caps, [batch])
    assert costs == {4}


def verify_prelude_3batch_diagnosis():
    # Proof of lem:bmcf-lb (corr-main.tex L483-511):
    # Collinear 3 facilities: f0=(0,0), f1=(0,1), f2=(0,1+Delta)
    for C, Delta in [(1, 10), (2, 10), (3, 15)]:
        fac_locs = [(0, 0), (0, 1), (0, 1 + Delta)]
        fac_caps = [C, C, C]
        assert manhattan(fac_locs[0], fac_locs[1]) == 1
        assert manhattan(fac_locs[1], fac_locs[2]) == Delta

        # Exact 3-batch sequence: C at f0, C at f1, C at f1
        timed = (
            [(fac_locs[0], t) for t in range(C)] +
            [(fac_locs[1], C + t) for t in range(C)] +
            [(fac_locs[1], 2 * C + t) for t in range(C)]
        )
        batches = bmcf_batches(timed, B=C, tau=C, flush_end=True)
        assert batches == [[fac_locs[0]] * C, [fac_locs[1]] * C, [fac_locs[1]] * C]

        costs = bmcf_cost(fac_locs, fac_caps, batches)
        assert costs == {C * Delta}

        req_locs = [loc for loc, _ in timed]
        opt = opt_cost(fac_locs, fac_caps, req_locs)
        # Paper claimed OPT <= C, whereas actually OPT == C * Delta!
        assert opt == C * Delta
        assert opt > C
        assert Fraction(C * Delta, opt) == Fraction(1, 1)

    # Genuinely non-collinear triangle case: d(f0,f1)=1, d(f1,f2)=Delta, d(f0,f2)=Delta-1
    # e.g. f0=(0,1), f1=(1,1), f2=(0,Delta): d(f0,f1)=1, d(f1,f2)=1+(Delta-1)=Delta, d(f0,f2)=Delta-1
    for C, Delta in [(1, 8), (2, 10)]:
        fac_locs = [(0, 1), (1, 1), (0, Delta)]
        assert not (
            fac_locs[0][0] == fac_locs[1][0] == fac_locs[2][0]
            or fac_locs[0][1] == fac_locs[1][1] == fac_locs[2][1]
        ), "Must be non-collinear"
        fac_caps = [C, C, C]
        assert manhattan(fac_locs[0], fac_locs[1]) == 1
        assert manhattan(fac_locs[1], fac_locs[2]) == Delta
        assert manhattan(fac_locs[0], fac_locs[2]) == Delta - 1
        req_locs = [fac_locs[0]] * C + [fac_locs[1]] * (2 * C)
        opt = opt_cost(fac_locs, fac_caps, req_locs)
        # Either f0 serves itself (cost 0) and f1 sends C to f2 (cost C*Delta),
        # or f0 sends C to f2 (cost C*(Delta-1)) and f1 sends C to f0 (cost C*1).
        assert opt == C * Delta > C


def verify_universal_upper_bound_exhaustive():
    # Check bmcf_threeFacility_upper_bound: (Delta-2)*BMCF <= (5*Delta+6)*OPT
    # For C=1, Delta=8, check ALL sequences of length <= 3 on {f0, f1, f2} (and an intermediate point)
    # and all batching splits (B >= C = 1 or any batch partition)
    C = 1
    Delta = 8
    f0, f1, f2 = (0, 0), (0, 1), (0, 1 + Delta)
    fac_locs = [f0, f1, f2]
    fac_caps = [C, C, C]
    pts = [f0, f1, f2, (0, 4)]

    for length in range(1, 3 * C + 1):
        for seq in product(pts, repeat=length):
            opt = opt_cost(fac_locs, fac_caps, list(seq))
            # Check all batch partitions of seq
            # For length <= 3, bitmask of length-1 splits
            for mask in range(1 << (length - 1)):
                batches = []
                cur = [seq[0]]
                for i in range(length - 1):
                    if (mask >> i) & 1:
                        batches.append(cur)
                        cur = [seq[i + 1]]
                    else:
                        cur.append(seq[i + 1])
                batches.append(cur)
                for b_cost in bmcf_cost(fac_locs, fac_caps, batches):
                    assert (Delta - 2) * b_cost <= (5 * Delta + 6) * opt
                    assert b_cost <= 8 * opt
                    if opt <= C:
                        assert b_cost < C * Delta

    # Also verify non-vacuity 3x12 witness from BMCFLowerBoundRefutation.lean:494-525
    C2, Delta2 = 2, 10
    nf0, nf1, nf2 = (1, 0), (1, 1), (1, 11)
    assert manhattan(nf0, nf1) == 1 and manhattan(nf1, nf2) == Delta2
    timed2 = [(nf1, 0), (nf1, 1), (nf1, 2), (nf1, 3)]
    batches2 = bmcf_batches(timed2, B=2, tau=2, flush_end=True)
    assert batches2 == [[nf1, nf1], [nf1, nf1]]
    costs2 = bmcf_cost([nf0, nf1, nf2], [C2, C2, C2], batches2)
    opt2 = opt_cost([nf0, nf1, nf2], [C2, C2, C2], [nf1] * 4)
    assert costs2 == {2} and opt2 == 2
    assert 0 < opt2 and opt2 < C2 * Delta2


if __name__ == "__main__":
    verify_worked_example()
    verify_prelude_3batch_diagnosis()
    verify_universal_upper_bound_exhaustive()
    print("ALL_CHECKS_PASSED_2602_05953")
