#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2602.04867 (ZERO floats, zero repo code reuse).
Derived directly from formal-papers-audit/play_b/specs/2602.04867.md and main.tex.
"""

from fractions import Fraction
from itertools import combinations
import math


def verify_910_construction():
    # Base blocks G_1..G_10 of [60]
    G = [frozenset(range(6 * (i - 1) + 1, 6 * i + 1)) for i in range(1, 11)]
    assert len(G) == 10
    assert set().union(*G) == set(range(1, 61))
    for i in range(10):
        assert len(G[i]) == 6
        for j in range(i + 1, 10):
            assert G[i].isdisjoint(G[j])

    U1 = frozenset().union(*G[:5])
    U2 = frozenset().union(*G[5:])
    assert U1 == frozenset(range(1, 31))
    assert U2 == frozenset(range(31, 61))
    assert U1.isdisjoint(U2)

    P = [frozenset({2 * i - 1, 2 * i}) for i in range(1, 16)]
    Q = [frozenset({30 + 2 * i - 1, 30 + 2 * i}) for i in range(1, 16)]
    assert len(P) == 15 and len(Q) == 15

    B1 = {p1 | p2 | p3 for p1, p2, p3 in combinations(P, 3)}
    B2 = {q1 | q2 | q3 for q1, q2, q3 in combinations(Q, 3)}
    assert len(B1) == math.comb(15, 3) == 455
    assert len(B2) == math.comb(15, 3) == 455
    B = B1 | B2
    assert len(B) == 910
    assert all(len(blk) == 6 for blk in B)

    # Worked example from main.tex L210-220
    S_work = frozenset({1, 2, 7, 9, 31, 45})
    B_work = P[0] | P[3] | P[4]
    assert B_work == frozenset({1, 2, 7, 8, 9, 10})
    assert B_work in B1
    assert len(S_work & B_work) == 4 >= 3

    # Theorem 1 proof-text typo (main.tex L182): pi_1(1) U pi_1(2) U P_3 has size 4, omits 3
    pi1 = {x: P[(x - 1) // 2] for x in range(1, 31)}
    bad_B = pi1[1] | pi1[2] | P[2]
    assert len(bad_B) == 4
    assert 3 not in bad_B
    assert bad_B not in B

    # Sharpness: covering radius is exactly 3 (not 2)
    S0 = frozenset({1, 3, 5, 31, 33, 35})
    assert all(len(S0 & blk) <= 3 for blk in B)

    # Lower bound (main.tex L267-287)
    N_ball = sum(math.comb(6, i) * math.comb(54, 6 - i) for i in range(3, 7))
    assert N_ball == 517870
    total_6 = math.comb(60, 6)
    assert total_6 == 50063860
    lower_bound = (total_6 + N_ball - 1) // N_ball
    assert lower_bound == 97


def verify_prop_general_m4_counterexample():
    # main.tex L317-323 at m = 4 (even), n = 8
    m = 4
    n = 2 * m
    assert m % 2 == 0 and n == 8
    U1 = frozenset({1, 2, 3, 4})
    U2 = frozenset({5, 6, 7, 8})
    P1 = [frozenset({1, 2}), frozenset({3, 4})]
    P2 = [frozenset({5, 6}), frozenset({7, 8})]
    assert U1.isdisjoint(U2) and (U1 | U2) == frozenset(range(1, n + 1))
    assert len(P1) == m // 2 and len(P2) == m // 2

    B1 = {p1 | p2 | p3 for p1, p2, p3 in combinations(P1, 3)}
    B2 = {q1 | q2 | q3 for q1, q2, q3 in combinations(P2, 3)}
    B = B1 | B2
    assert len(B) == 2 * math.comb(m // 2, 3) == 0
    assert B == set()

    S_ce = frozenset({1, 2, 3, 4, 5, 6})
    assert len(S_ce) == 6 and S_ce <= frozenset(range(1, 9))
    assert not any(len(S_ce & blk) >= 3 for blk in B)
    assert math.comb(8, 6) == 28


def verify_section6_388_and_828_and_intro():
    # Stars-and-bars x1 + x2 + x3 = 6
    compositions = [
        (x1, x2, 6 - x1 - x2)
        for x1 in range(7)
        for x2 in range(7 - x1)
    ]
    assert len(compositions) == math.comb(6 + 3 - 1, 3 - 1) == 28
    covering_comps = [c for c in compositions if max(c) >= 3]
    assert len(covering_comps) == 27
    assert [c for c in compositions if max(c) <= 2] == [(2, 2, 2)]
    assert Fraction(len(covering_comps), len(compositions)) == Fraction(27, 28)

    # (3, 3, 4) split: 388 blocks
    pairs_in_block = [
        [frozenset({6 * k + 1, 6 * k + 2}),
         frozenset({6 * k + 3, 6 * k + 4}),
         frozenset({6 * k + 5, 6 * k + 6})]
        for k in range(10)
    ]
    grp1 = [0, 1, 2]
    grp2 = [3, 4, 5]
    grp3 = [6, 7, 8, 9]

    def group_blocks(indices):
        ps = [p for idx in indices for p in pairs_in_block[idx]]
        return {p1 | p2 | p3 for p1, p2, p3 in combinations(ps, 3)}

    B388 = group_blocks(grp1) | group_blocks(grp2) | group_blocks(grp3)
    assert len(B388) == math.comb(9, 3) + math.comb(9, 3) + math.comb(12, 3) == 388

    # Balanced (2, 2, 2) counterexample to B388
    S_222 = frozenset({1, 2, 19, 20, 37, 38})
    assert all(len(S_222 & blk) <= 2 for blk in B388)

    # Exact uniform success probability of B388 vs claimed 27/28 (main.tex L488, L574)
    uncovered_222 = math.comb(18, 2) * math.comb(18, 2) * math.comb(24, 2)
    assert uncovered_222 == 6460884
    total_6 = math.comb(60, 6)
    covered_388 = total_6 - uncovered_222
    assert covered_388 == 43602976
    prob_388 = Fraction(covered_388, total_6)
    assert prob_388 == Fraction(10900744, 12515965)
    assert prob_388 != Fraction(27, 28)

    # 828-block two-augmentation refutation (main.tex L408-419, L488):
    # Check EVERY pair (I, J) of 4-block subsets of {0..9} fails to cover some (2,2,2) set!
    four_subsets = list(combinations(range(10), 4))
    assert len(four_subsets) == 210
    for I in four_subsets:
        I_set = set(I)
        for J in four_subsets:
            J_set = set(J)
            found = False
            for w1 in grp1:
                for w2 in grp2:
                    for w3 in grp3:
                        if ((w1 in I_set) + (w2 in I_set) + (w3 in I_set) <= 1 and
                                (w1 in J_set) + (w2 in J_set) + (w3 in J_set) <= 1):
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            assert found, f"Unexpected cover for I={I}, J={J}"

    # Explicitly build the 828-block (multiset count) families for both literal readings
    # Reading A: Group 1 + one block from Group 2 (twice), e.g., I={0,1,2,3}, J={0,1,2,4}
    aug_A1 = group_blocks([0, 1, 2, 3])
    aug_A2 = group_blocks([0, 1, 2, 4])
    assert 388 + len(aug_A1) + len(aug_A2) == 388 + 2 * math.comb(12, 3) == 828
    F_A = B388 | aug_A1 | aug_A2
    S_ce_A = frozenset({1, 2, 31, 32, 37, 38})  # w1=0, w2=5 (G6), w3=6 (G7)
    assert all(len(S_ce_A & blk) <= 2 for blk in F_A)

    # Reading B: One block from Group 2 + three blocks from Group 3 (twice)
    aug_B1 = group_blocks([3, 6, 7, 8])
    aug_B2 = group_blocks([4, 6, 7, 8])
    assert 388 + len(aug_B1) + len(aug_B2) == 828
    F_B = B388 | aug_B1 | aug_B2
    S_ce_B = frozenset({1, 2, 31, 32, 55, 56})  # w1=0, w2=5 (G6), w3=9 (G10)
    assert all(len(S_ce_B & blk) <= 2 for blk in F_B)

    # Repaired 3-augmentation: combine Group 1 with all 3 blocks of Group 2 -> 793 blocks
    F_793 = B388 | group_blocks([0, 1, 2, 3]) | group_blocks([0, 1, 2, 4]) | group_blocks([0, 1, 2, 5])
    assert len(F_793) == 793

    # Introduction line 95 arithmetic
    assert 6 * math.comb(9, 3) == 504 != 892
    assert 388 + 6 * math.comb(9, 3) == 892
    assert 2 * math.comb(12, 3) == 440 != 828
    assert 388 + 2 * math.comb(12, 3) == 828
    assert math.comb(15, 3) + 388 == 843


if __name__ == "__main__":
    verify_910_construction()
    verify_prop_general_m4_counterexample()
    verify_section6_388_and_828_and_intro()
    print("ALL_CHECKS_PASSED_2602_04867")
