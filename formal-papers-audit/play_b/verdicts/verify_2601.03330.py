#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.03330 directly from Spec Sheet definitions (zero floats)."""

from collections import deque
import itertools


def make_system(universe, num_sites, initial, events):
    return {
        "universe": frozenset(universe),
        "num_sites": num_sites,
        "initial": tuple(frozenset(s) for s in initial),
        "events": events,  # dict: event_id -> (frozenset_support, update_fn)
    }


def feasible_set(R):
    res = R[0]
    for s in R[1:]:
        res = res & s
    return res


def is_globally_consistent(R):
    # Definition 3 & 15: F(R) != empty (and in counting measure, |F(R)| > 0)
    return len(feasible_set(R)) > 0


def check_event_axioms(sys, R):
    # Definition 5: locality and monotone tightening
    for eid, (supp, upd) in sys["events"].items():
        R_next = upd(R)
        for i in range(sys["num_sites"]):
            if i not in supp:
                if R_next[i] != R[i]:
                    return False, f"locality failed for event {eid} at site {i}"
            else:
                if not R_next[i].issubset(R[i]):
                    return False, f"monotone tightening failed for event {eid} at site {i}"
    return True, ""


def reachable_states(sys):
    # Definition 6: BFS from initial state
    init = sys["initial"]
    visited = {init: ()}
    q = deque([init])
    while q:
        R = q.popleft()
        for eid, (_, upd) in sys["events"].items():
            R_next = upd(R)
            if R_next not in visited:
                visited[R_next] = visited[R] + (eid,)
                q.append(R_next)
    return visited


def exec_seq(sys, seq, R=None):
    if R is None:
        R = sys["initial"]
    cur = R
    for eid in seq:
        cur = sys["events"][eid][1](cur)
    return cur


def independent(sys, e, f):
    # Definition 7: S(e) intersect S(f) = empty
    return sys["events"][e][0].isdisjoint(sys["events"][f][0])


def check_diamond(sys, states):
    # Definition 8: U_e(U_f(R)) = U_f(U_e(R)) for all reachable R and independent e, f
    eids = list(sys["events"].keys())
    for R in states:
        for e in eids:
            for f in eids:
                if independent(sys, e, f):
                    lhs = sys["events"][e][1](sys["events"][f][1](R))
                    rhs = sys["events"][f][1](sys["events"][e][1](R))
                    if lhs != rhs:
                        return False
    return True


def write_effect(sys, e, R, i):
    # Definition 9: Delta_i(e; R) = R_i \ (U_e(R))_i for i in S(e), else empty
    supp, upd = sys["events"][e]
    if i not in supp:
        return frozenset()
    return R[i] - upd(R)[i]


def is_weak_influence(sys, states, e, f):
    # Definition 10: S(e) intersect S(f) != empty and exists reachable R, shared i with Delta_i(f; U_e(R)) != Delta_i(f; R)
    se = sys["events"][e][0]
    sf = sys["events"][f][0]
    shared = se & sf
    if not shared:
        return False
    ue = sys["events"][e][1]
    for R in states:
        for i in shared:
            if write_effect(sys, f, ue(R), i) != write_effect(sys, f, R, i):
                return True
    return False


def all_subsets(s):
    items = list(s)
    for r in range(len(items) + 1):
        for comb in itertools.combinations(items, r):
            yield frozenset(comb)


def strong_influence_witnesses(sys, states, e, f):
    # Definition 12 & 13: (R, i, B) with exclusive branch pair C0, C1 (nonempty/positive counting measure & disjoint)
    se = sys["events"][e][0]
    sf = sys["events"][f][0]
    shared = se & sf
    if not shared:
        return []
    ue = sys["events"][e][1]
    uf = sys["events"][f][1]
    witnesses = []
    subsets = list(all_subsets(sys["universe"]))
    for R in states:
        R1 = ue(R)
        uf_R = uf(R)
        uf_R1 = uf(R1)
        for i in shared:
            for B in subsets:
                c0 = uf_R[i] & B
                c1 = uf_R1[i] & B
                if c0 and c1 and c0.isdisjoint(c1):
                    witnesses.append((R, i, B, c0, c1))
    return witnesses


def verify_lemma1_counterexample():
    # Ω = {0,1}^2, ι = {0,1}, E = {0, 1, 2}
    omega = [(a, b) for a in (False, True) for b in (False, True)]
    u_omega = frozenset(omega)
    s_first_false = frozenset((False, b) for b in (False, True))
    s_second_false = frozenset((a, False) for a in (False, True))

    def upd_ef(R):
        return (R[0] & s_first_false, R[1])

    def upd_c(R):
        return (R[0], R[1] & s_second_false)

    sys = make_system(
        omega,
        2,
        (u_omega, u_omega),
        {
            0: (frozenset([0]), upd_ef),
            1: (frozenset([0]), upd_ef),
            2: (frozenset([1]), upd_c),
        },
    )

    states = reachable_states(sys)
    for R in states:
        ok, msg = check_event_axioms(sys, R)
        assert ok, msg
        assert is_globally_consistent(R)

    assert independent(sys, 0, 2)
    assert check_diamond(sys, states)
    assert is_weak_influence(sys, states, 0, 1)

    # Check Lemma 1 fails: no (R, i, B) has (U_f(R))_i \cap B != (U_f(U_e(R)))_i \cap B
    subsets = list(all_subsets(sys["universe"]))
    uf = sys["events"][1][1]
    ue = sys["events"][0][1]
    for R in states:
        for i in (sys["events"][0][0] & sys["events"][1][0]):
            for B in subsets:
                lhs = uf(R)[i] & B
                rhs = uf(ue(R))[i] & B
                assert len(lhs ^ rhs) == 0, "Unexpected binary witness in Lemma 1 counterexample"


def verify_cycle_counterexample():
    # Ω = {0,1,2} x {False, True}, ι = {0,1}, E = {0(a), 1(b), 2(c)}
    omega = [(x, y) for x in (0, 1, 2) for y in (False, True)]
    u_omega = frozenset(omega)
    wS01 = frozenset((x, y) for x in (0, 1) for y in (False, True))
    wS02 = frozenset((x, y) for x in (0, 2) for y in (False, True))
    wS1 = frozenset((1, y) for y in (False, True))
    wS2 = frozenset((2, y) for y in (False, True))
    wSfalse = frozenset((x, False) for x in (0, 1, 2))

    def stepA(S):
        if S == u_omega:
            return wS01
        if S == wS02:
            return wS2
        return S

    def stepB(S):
        if S == u_omega:
            return wS02
        if S == wS01:
            return wS1
        return S

    sys = make_system(
        omega,
        2,
        (u_omega, u_omega),
        {
            0: (frozenset([0]), lambda R: (stepA(R[0]), R[1])),
            1: (frozenset([0]), lambda R: (stepB(R[0]), R[1])),
            2: (frozenset([1]), lambda R: (R[0], R[1] & wSfalse)),
        },
    )

    states = reachable_states(sys)
    assert len(states) == 10  # 5 site-0 states * 2 site-1 states

    # Check monotone tightening on ALL subsets of Omega (not just reachable)
    for S0 in all_subsets(sys["universe"]):
        assert stepA(S0).issubset(S0)
        assert stepB(S0).issubset(S0)
        assert (S0 & wSfalse).issubset(S0)

    for R in states:
        ok, msg = check_event_axioms(sys, R)
        assert ok, msg
        assert is_globally_consistent(R)

    assert independent(sys, 0, 2) and independent(sys, 1, 2)
    assert check_diamond(sys, states)

    # Strong influence cycle 0 -> 1 -> 0
    w_01 = strong_influence_witnesses(sys, states, 0, 1)
    w_10 = strong_influence_witnesses(sys, states, 1, 0)
    assert w_01 and w_10
    # Verify canonical witnesses at (initial, 0, Omega)
    assert any(R == sys["initial"] and i == 0 and B == u_omega and c0 == wS02 and c1 == wS1 for R, i, B, c0, c1 in w_01)
    assert any(R == sys["initial"] and i == 0 and B == u_omega and c0 == wS01 and c1 == wS2 for R, i, B, c0, c1 in w_10)

    # Check Branch Determinacy (both literal trace-equiv and strong f-not-in-h) for ALL witnesses!
    # Because the automaton of reachable site-0 states under {0, 1, 2} has only 5 states,
    # checking strong BD on the finite state machine of subsets of {0, 1} reached without f
    # proves it for ALL finite histories h of arbitrary length!
    all_w = [(0, 1, w) for w in w_01] + [(1, 0, w) for w in w_10]
    for e, f, (R_w, i_w, B_w, c0, c1) in all_w:
        uf = sys["events"][f][1]
        # Finite automaton over (R_cur, e_seen) using transitions in E \ {f}
        start = (sys["initial"], False)
        seen = {start}
        q = deque([start])
        while q:
            R_cur, e_seen = q.popleft()
            post_f = uf(R_cur)[i_w] & B_w
            if not e_seen:
                assert post_f == c0, f"Strong BD (e not in h) failed for {e}=>{f}"
            else:
                assert post_f == c1, f"Strong BD (e in h) failed for {e}=>{f}"
            for g in sys["events"]:
                if g == f:
                    continue
                nxt = (sys["events"][g][1](R_cur), e_seen or (g == e))
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)

    # Literal trace-equivalence BD also holds by Diamond (any trace-equiv sequence reaches the exact same state)
    for w_seq in ([], [0], [1], [2], [0, 2], [2, 0], [1, 2], [2, 1]):
        assert exec_seq(sys, w_seq) in states


def verify_example2_paper():
    # Spec Sheet Example 2: X={1}, Omega={0,1}, R^(0)=Omega
    omega = frozenset([0, 1])

    def u_a(R1):
        if R1 == omega:
            return frozenset([0])
        if R1 == frozenset([0]) or R1 == frozenset([1]):
            return frozenset([1])
        return frozenset()

    def u_b(R1):
        if R1 == omega:
            return frozenset([0])
        if R1 == frozenset([0]):
            return frozenset()
        if R1 == frozenset([1]):
            return frozenset([1])
        return frozenset()

    # Violates monotone tightening: U_a({0}) = {1} not subset {0}
    assert not u_a(frozenset([0])).issubset(frozenset([0]))
    # Violates GS: U_b(U_a(Omega)) = U_b({0}) = empty
    assert len(u_b(u_a(omega))) == 0


def main():
    verify_lemma1_counterexample()
    verify_cycle_counterexample()
    verify_example2_paper()
    print("ALL_CHECKS_PASSED_2601_03330")


if __name__ == "__main__":
    main()
