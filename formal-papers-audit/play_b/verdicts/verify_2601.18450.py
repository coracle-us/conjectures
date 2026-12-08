#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.18450 directly from Spec Sheet definitions (zero floats)."""

import itertools
import sys


def is_binary_matrix(M):
    m = len(M)
    assert m >= 1
    n = len(M[0])
    assert n >= 1
    for row in M:
        assert len(row) == n
        for x in row:
            assert x in (0, 1)
    return m, n


def has_distinct_rows(M):
    return len({tuple(r) for r in M}) == len(M)


def has_distinct_cols(M):
    m, n = len(M), len(M[0])
    cols = {tuple(M[r][c] for r in range(m)) for c in range(n)}
    return len(cols) == n


def has_no_all_zero_col(M):
    m, n = len(M), len(M[0])
    return all(any(M[r][c] == 1 for r in range(m)) for c in range(n))


def is_heavy_col(M, k):
    # Definition 1: ones >= zeros (equivalently ones >= ceil(m/2))
    m = len(M)
    ones = sum(1 for r in range(m) if M[r][k] == 1)
    zeros = m - ones
    assert (ones >= zeros) == (ones >= (m + 1) // 2)
    return ones >= zeros


def has_heavy_col(M):
    n = len(M[0])
    return any(is_heavy_col(M, k) for k in range(n))


def reduce_matrix(M, k, b):
    # Definition 4 & 7: select rows with M[r][k] == b, delete column k
    return [row[:k] + row[k + 1:] for row in M if row[k] == b]


def alg_A1(M):
    """Exact transcription of Algorithm 1 from Heavy_Columns_arXiv_corrected.tex L193-223."""
    m, n = is_binary_matrix(M)
    if n == 1:
        return is_heavy_col(M, 0)
    for k in range(n):
        Sk = []
        M0 = reduce_matrix(M, k, 0)
        M1 = reduce_matrix(M, k, 1)
        if M0:
            Sk.append(M0)
        if M1:
            Sk.append(M1)
        for K in Sk:
            if not has_heavy_col(K):
                return False
        for K in Sk:
            if not alg_A1(K):
                return False
    return True


def alg_A2(M, include_line0=True):
    """Exact transcription of Algorithm 2 from Heavy_Columns_arXiv_corrected.tex L285-327."""
    m, n = is_binary_matrix(M)
    if include_line0 and m == 1 and n > 1:
        return True
    if n == 1:
        return is_heavy_col(M, 0)
    for k in range(n):
        M0 = reduce_matrix(M, k, 0)
        M1 = reduce_matrix(M, k, 1)
        if len(M0) == 1:  # Line 13: if |M_k^0| = 1 then return True
            return True
        Sk = []
        if M0:
            Sk.append(M0)
        if M1:
            Sk.append(M1)
        for K in Sk:
            if not has_heavy_col(K):  # Line 20: all columns have more zeros than ones
                return False
        for K in Sk:
            if not alg_A2(K, include_line0=include_line0):
                return False
    return True


def main():
    # Witness 1: counterexampleMatrix (5x4)
    M1 = [
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
        [1, 0, 0, 1],
        [0, 0, 0, 0],
    ]
    assert is_binary_matrix(M1) == (5, 4)
    assert has_distinct_rows(M1)
    assert has_distinct_cols(M1)
    assert has_no_all_zero_col(M1)
    assert not has_heavy_col(M1)
    assert alg_A2(M1) is True
    assert alg_A1(M1) is False

    # Check all 4! = 24 column permutations of M1
    for perm in itertools.permutations(range(4)):
        Mp = [[row[j] for j in perm] for row in M1]
        assert alg_A2(Mp) is True

    # Witness 2: counterexampleMatrixNoZeroRow (5x5)
    M2 = [[1 if (j == i or j == (i + 1) % 5) else 0 for j in range(5)] for i in range(5)]
    assert is_binary_matrix(M2) == (5, 5)
    assert has_distinct_rows(M2)
    assert has_distinct_cols(M2)
    assert has_no_all_zero_col(M2)
    assert all(any(x == 1 for x in row) for row in M2)
    assert not has_heavy_col(M2)
    assert alg_A2(M2) is True
    assert alg_A1(M2) is False

    # Check all 5! = 120 column permutations of M2
    for perm in itertools.permutations(range(5)):
        Mp = [[row[j] for j in perm] for row in M2]
        assert alg_A2(Mp) is True

    # Witness 3: counterexampleMatrixNoLine0 (5x4)
    M3 = [
        [0, 0, 0, 0],
        [0, 1, 0, 1],
        [0, 1, 1, 0],
        [1, 0, 0, 1],
        [1, 0, 1, 0],
    ]
    assert is_binary_matrix(M3) == (5, 4)
    assert has_distinct_rows(M3)
    assert has_distinct_cols(M3)
    assert has_no_all_zero_col(M3)
    assert not has_heavy_col(M3)
    assert alg_A2(M3, include_line0=False) is True
    assert alg_A2(M3, include_line0=True) is True

    # Remark witnesses
    M_1x3 = [[0, 0, 0]]
    assert alg_A2(M_1x3) is True and not has_heavy_col(M_1x3)

    print("ALL_CHECKS_PASSED_2601_18450")


if __name__ == "__main__":
    main()
