#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2603.00210 directly from main.tex (zero floats).

Scope note: verifies finite bounded-quantifier OPT(i, p) evaluation and Delta_0 decidability
on explicit finite witnesses (n=3, k=2). Formal arithmetical provability (T |- OPT(i, p) in
reflexive Q) rests on the Lean formalization (LogicalFoundations.lean), not this Python script.
"""

import itertools


def decode_base(p, base, length):
    digits = []
    x = p
    for _ in range(length):
        digits.append(x % base)
        x //= base
    return digits, x == 0


def u_conf(assign, dist):
    """U_conf(Pi; d) := - sum_{C in Pi} sum_{{i,j} subset C} 1{d(i,j) = 1} (main.tex L467)."""
    n = len(assign)
    penalty = 0
    for i in range(n):
        for j in range(i + 1, n):
            if assign[i] == assign[j] and dist[i][j] == 1:
                penalty += 1
    return -penalty


def is_valid_k_partition(assign, k):
    n = len(assign)
    if not (1 <= k <= n):
        return False
    if any(c < 0 or c >= k for c in assign):
        return False
    used = set(assign)
    return len(used) == k


def opt_pred(p, n, k, dist):
    """Exact bounded decision procedure for OPT(i, p) from main.tex L1695-1700."""
    assign, exact_len = decode_base(p, k + 1, n)
    if not exact_len or not is_valid_k_partition(assign, k):
        return False
    val = u_conf(assign, dist)
    # Bounded universal quantifier over all p' < (k+1)^n
    for p_prime in range((k + 1) ** n):
        a2, ok = decode_base(p_prime, k + 1, n)
        if ok and is_valid_k_partition(a2, k):
            if u_conf(a2, dist) > val:
                return False
    return True


def main():
    # 3-vertex path 0 - 1 - 2 (2-colorable; edge set {(0,1), (1,2)})
    n, k = 3, 2
    dist = [
        [0, 1, 2],
        [1, 0, 1],
        [2, 1, 0],
    ]
    # Verify metric axioms (main.tex L385-388)
    for i in range(n):
        for j in range(n):
            assert (dist[i][j] == 0) == (i == j)
            assert dist[i][j] == dist[j][i]
            for l in range(n):
                assert dist[i][l] <= dist[i][j] + dist[j][l]

    # Check decodeAssignCode 3 2 3 = [0, 1, 0] and 3 2 9 = [0, 0, 1]
    a_opt, ok1 = decode_base(3, 3, 3)
    a_sub, ok2 = decode_base(9, 3, 3)
    assert ok1 and a_opt == [0, 1, 0]
    assert ok2 and a_sub == [0, 0, 1]
    assert u_conf(a_opt, dist) == 0
    assert u_conf(a_sub, dist) == -1
    assert opt_pred(3, n, k, dist) is True
    assert opt_pred(9, n, k, dist) is False

    # Verify bounded decidability of the finite witness set {i : exists p < (k+1)^n, OPT(i, p)}
    # (which coincides with PerfectCert_T for sound r.e. T >= Q once T |- OPT is established in Lean):
    perfect_cert_holds = any(opt_pred(p, n, k, dist) for p in range((k + 1) ** n))
    assert perfect_cert_holds is True

    # Also verify for non-2-colorable K_3 (n=3, k=2): opt_pred still holds for suboptimal
    # valid partitions achieving max U_conf = -1 (so witness membership is non-empty and finite-decidable).
    dist_k3 = [
        [0, 1, 1],
        [1, 0, 1],
        [1, 1, 0],
    ]
    opt_codes_k3 = [p for p in range((k + 1) ** n) if opt_pred(p, n, k, dist_k3)]
    assert len(opt_codes_k3) > 0

    print("ALL_CHECKS_PASSED_2603_00210")


if __name__ == "__main__":
    main()
