#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2604.01507 directly from Spec Sheet definitions (zero floats)."""

from fractions import Fraction
import math
import os
import subprocess
import tempfile

PALEY29_MASK = [
    332473074, 128075237, 256150474, 512300948, 487730985, 438591059, 340311207,
    143751503, 287503006, 38135101, 76270202, 152540404, 305080808, 73290705,
    146581410, 293162820, 49454729, 98909458, 197818916, 395637832, 254404753,
    508809506, 480748101, 424625291, 312379671, 87888431, 175776862, 351553724,
    166236537,
]

NONVT29_MASK = [
    257354496, 367752448, 194982112, 486048736, 304475616, 330220060, 144273180,
    510931996, 141533275, 16145513, 237656786, 324638289, 166039174, 66077143,
    495199859, 262215993, 345413974, 104662823, 407065525, 457313646, 354626253,
    18003898, 311180171, 104985198, 406386727, 80391349, 445891723, 84727245,
    89999546,
]


def adj_from_masks(masks):
    n = len(masks)
    A = [[(masks[u] >> v) & 1 for v in range(n)] for u in range(n)]
    for u in range(n):
        assert A[u][u] == 0
        for v in range(n):
            assert A[u][v] == A[v][u]
    return A


def check_srg(A, n, k, lam, mu):
    assert len(A) == n
    for u in range(n):
        assert sum(A[u]) == k
        for v in range(u + 1, n):
            common = sum(A[u][w] * A[v][w] for w in range(n))
            if A[u][v] == 1:
                assert common == lam, f"adj ({u},{v}) common={common} != {lam}"
            else:
                assert common == mu, f"nonadj ({u},{v}) common={common} != {mu}"


def has_zero_common_non_nbr_edge(A, v):
    n = len(A)
    non_nbrs = [u for u in range(n) if u != v and A[v][u] == 0]
    for i, u in enumerate(non_nbrs):
        for w in non_nbrs[i + 1:]:
            if A[u][w] == 1:
                # Check if all common neighbors of u, w are neighbors of v
                if all(A[v][x] == 1 for x in range(n) if A[u][x] == 1 and A[w][x] == 1):
                    return (u, w)
    return None


def build_scaled_grover_walk(A, k):
    """
    Build k * U_G directly from def:UG:
      H = span{|u, e> : u in V, A[u][v]=1}
      C_loc |u, v> = (2/k) sum_{w in N(u)} |u, w> - |u, v>
      S_sh |u, w> = |w, u>
    S_sh * (I tensor C_loc) maps |u, v> -> (2/k) sum_{w in N(u)} |w, u> - |v, u>.
    Multiplying by k gives integer entries:
      (k * U_G)[(w, u), (u, v)] += 2  for all v in N(u), w in N(u)
      (k * U_G)[(v, u), (u, v)] -= k
    """
    n = len(A)
    darts = [(u, v) for u in range(n) for v in range(n) if A[u][v] == 1]
    idx = {d: i for i, d in enumerate(darts)}
    m = len(darts)
    assert m == n * k
    M = [[0] * m for _ in range(m)]
    nbrs = [[v for v in range(n) if A[u][v] == 1] for u in range(n)]
    for col, (u, v) in enumerate(darts):
        for w in nbrs[u]:
            row = idx[(w, u)]
            M[row][col] += 2
        row_back = idx[(v, u)]
        M[row_back][col] -= k
    return M


C_HESSENBERG_CHARPOLY = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1 % p;
    a %= p;
    if (a < 0) a += p;
    while (e > 0) {
        if (e & 1) r = (int64_t)((__int128)r * a % p);
        a = (int64_t)((__int128)a * a % p);
        e >>= 1;
    }
    return r;
}

static int64_t mod_inv(int64_t a, int64_t p) {
    return mod_pow(a, p - 2, p);
}

// Compute charpoly of n x n matrix A mod prime p:
// Returns coefficients c[0..n] where det(x I - A) = sum_{i=0}^n c[i] x^i (c[n] = 1).
void charpoly_mod(int n, const int64_t *A_in, int64_t p, int64_t *c_out) {
    int64_t *H = (int64_t *)malloc((size_t)n * n * sizeof(int64_t));
    for (int i = 0; i < n * n; i++) {
        int64_t v = A_in[i] % p;
        if (v < 0) v += p;
        H[i] = v;
    }

    // Reduce H to upper Hessenberg form via similarity transforms over F_p
    for (int k = 0; k < n - 2; k++) {
        int piv = -1;
        for (int i = k + 1; i < n; i++) {
            if (H[i * n + k] != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != k + 1) {
            // swap rows piv and k+1, then swap cols piv and k+1
            for (int j = k; j < n; j++) {
                int64_t tmp = H[(k + 1) * n + j];
                H[(k + 1) * n + j] = H[piv * n + j];
                H[piv * n + j] = tmp;
            }
            for (int i = 0; i < n; i++) {
                int64_t tmp = H[i * n + (k + 1)];
                H[i * n + (k + 1)] = H[i * n + piv];
                H[i * n + piv] = tmp;
            }
        }
        int64_t inv = mod_inv(H[(k + 1) * n + k], p);
        for (int i = k + 2; i < n; i++) {
            if (H[i * n + k] == 0) continue;
            int64_t factor = (int64_t)((__int128)H[i * n + k] * inv % p);
            // row_i <- row_i - factor * row_{k+1}
            H[i * n + k] = 0;
            for (int j = k + 1; j < n; j++) {
                int64_t val = (H[i * n + j] - (__int128)factor * H[(k + 1) * n + j]) % p;
                if (val < 0) val += p;
                H[i * n + j] = val;
            }
            // col_{k+1} <- col_{k+1} + factor * col_i
            for (int r = 0; r < n; r++) {
                int64_t val = (H[r * n + (k + 1)] + (__int128)factor * H[r * n + i]) % p;
                H[r * n + (k + 1)] = val;
            }
        }
    }

    // DP for charpoly of upper Hessenberg matrix H:
    // P[k] = charpoly of top-left k x k submatrix, P[0] = 1
    int64_t *P = (int64_t *)calloc((size_t)(n + 1) * (n + 1), sizeof(int64_t));
    P[0] = 1;
    for (int k = 1; k <= n; k++) {
        // P[k] = (x - H[k-1, k-1]) * P[k-1]
        int64_t diag = H[(k - 1) * n + (k - 1)];
        for (int d = 0; d < k; d++) {
            int64_t prev = P[(k - 1) * (n + 1) + d];
            P[k * (n + 1) + (d + 1)] = (P[k * (n + 1) + (d + 1)] + prev) % p;
            int64_t sub = (P[k * (n + 1) + d] - (__int128)diag * prev) % p;
            if (sub < 0) sub += p;
            P[k * (n + 1) + d] = sub;
        }
        // Subtract contributions from subdiagonal chain:
        // - sum_{i=1}^{k-1} H[i-1, k-1] * (prod_{j=i}^{k-1} H[j, j-1]) * P[i-1]
        int64_t prod = 1;
        for (int i = k - 1; i >= 1; i--) {
            prod = (int64_t)((__int128)prod * H[i * n + (i - 1)] % p);
            if (prod == 0) break;
            int64_t coeff = (int64_t)((__int128)prod * H[(i - 1) * n + (k - 1)] % p);
            if (coeff == 0) continue;
            for (int d = 0; d <= i - 1; d++) {
                int64_t val = (P[k * (n + 1) + d] - (__int128)coeff * P[(i - 1) * (n + 1) + d]) % p;
                if (val < 0) val += p;
                P[k * (n + 1) + d] = val;
            }
        }
    }
    for (int d = 0; d <= n; d++) {
        c_out[d] = P[n * (n + 1) + d];
    }
    free(P);
    free(H);
}
"""


def compile_charpoly_lib(tmpdir):
    c_path = os.path.join(tmpdir, "hess.c")
    so_path = os.path.join(tmpdir, "hess.so")
    with open(c_path, "w") as f:
        f.write(C_HESSENBERG_CHARPOLY)
    subprocess.run(["clang", "-O3", "-shared", "-fPIC", c_path, "-o", so_path], check=True)
    import ctypes
    lib = ctypes.CDLL(so_path)
    lib.charpoly_mod.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.charpoly_mod.restype = None
    return lib, ctypes


def charpolys_equal_over_Z(M1, M2, spectral_radius_bound):
    """
    Deterministic CRT proof that det(x I - M1) == det(x I - M2) in Z[x].
    Since all eigenvalues of U_G have |mu|=1, eigenvalues of (s * U_G) have |mu| <= s.
    Any coefficient of det(x I - M) is bounded by binom(m, m//2) * s^(m//2) <= (1 + s)^m.
    We use enough 31-bit primes P_i so prod P_i > 2 * (1 + s)^m.
    """
    m = len(M1)
    assert len(M2) == m
    coeff_bound = (1 + spectral_radius_bound) ** m
    need_prod = 2 * coeff_bound + 1

    # Generate primes descending from 2^31 - 1
    primes = []
    prod = 1
    cand = (1 << 31) - 1
    while prod <= need_prod:
        is_p = True
        d = 3
        while d * d <= cand:
            if cand % d == 0:
                is_p = False
                break
            d += 2
        if is_p:
            primes.append(cand)
            prod *= cand
        cand -= 2

    with tempfile.TemporaryDirectory() as tmpdir:
        lib, ctypes = compile_charpoly_lib(tmpdir)
        arr1 = (ctypes.c_int64 * (m * m))(*[x for row in M1 for x in row])
        arr2 = (ctypes.c_int64 * (m * m))(*[x for row in M2 for x in row])
        out1 = (ctypes.c_int64 * (m + 1))()
        out2 = (ctypes.c_int64 * (m + 1))()
        for p in primes:
            lib.charpoly_mod(m, arr1, p, out1)
            lib.charpoly_mod(m, arr2, p, out2)
            for i in range(m + 1):
                if out1[i] != out2[i]:
                    return False, len(primes)
    return True, len(primes)


# ---- Exact Cyclotomic Field Q(zeta_p) arithmetic (zero floats) ----

def poly_mod(a, mod_poly):
    a = list(a)
    deg_m = len(mod_poly) - 1
    assert mod_poly[-1] == 1
    while len(a) - 1 >= deg_m:
        c = a.pop()
        if c != 0:
            shift = len(a) - deg_m
            for i in range(deg_m):
                a[shift + i] -= c * mod_poly[i]
    while a and a[-1] == 0:
        a.pop()
    return a


def cyc_add(a, b, phi):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return poly_mod(res, phi)


def cyc_sub(a, b, phi):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] -= x
    return poly_mod(res, phi)


def cyc_mul(a, b, phi):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return poly_mod(res, phi)


def cyc_conj(a, p, phi):
    # Conjugation sends zeta^r -> zeta^(p - r)
    res = [Fraction(0)] * p
    for i, x in enumerate(a):
        res[(p - i) % p] += x
    return poly_mod(res, phi)


def zeta_pow(r, p, phi):
    res = [Fraction(0)] * p
    res[r % p] = Fraction(1)
    return poly_mod(res, phi)


def rank_over_cyc(rows, p, phi):
    """Exact Gaussian elimination over Q(zeta_p) (using extended Euclidean inversion)."""
    def poly_inv(a):
        # Extended GCD in Q[x] for a mod phi
        r0, r1 = list(phi), list(a)
        t0, t1 = [], [Fraction(1)]
        while r1:
            # divide r0 by r1
            q = [Fraction(0)] * max(0, len(r0) - len(r1) + 1)
            rem = list(r0)
            while len(rem) >= len(r1) and rem:
                d = len(rem) - len(r1)
                c = rem[-1] / r1[-1]
                q[d] = c
                for i in range(len(r1)):
                    rem[d + i] -= c * r1[i]
                while rem and rem[-1] == 0:
                    rem.pop()
            r0, r1 = r1, rem
            # t_next = t0 - q * t1
            qt1 = [Fraction(0)] * (len(q) + len(t1))
            for i, x in enumerate(q):
                for j, y in enumerate(t1):
                    qt1[i + j] += x * y
            while qt1 and qt1[-1] == 0:
                qt1.pop()
            t_next = [
                (t0[i] if i < len(t0) else Fraction(0)) - (qt1[i] if i < len(qt1) else Fraction(0))
                for i in range(max(len(t0), len(qt1)))
            ]
            while t_next and t_next[-1] == 0:
                t_next.pop()
            t0, t1 = t1, t_next
        assert len(r0) == 1
        inv_c = Fraction(1) / r0[0]
        return poly_mod([x * inv_c for x in t0], phi)

    mat = [[list(cell) for cell in row] for row in rows]
    nrows = len(mat)
    ncols = len(mat[0])
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if mat[r][col]:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = poly_inv(mat[rank][col])
        for c in range(col, ncols):
            mat[rank][c] = cyc_mul(mat[rank][c], inv_p, phi)
        for r in range(nrows):
            if r != rank and mat[r][col]:
                fac = mat[r][col]
                for c in range(col, ncols):
                    mat[r][c] = cyc_sub(mat[r][c], cyc_mul(fac, mat[rank][c], phi), phi)
        rank += 1
    return rank


def verify_intermediate_counterexamples():
    # 1. prop:key on Paley(17) at j=1
    p17 = 17
    phi17 = [Fraction(1)] * p17
    S17 = [1, 2, 4, 8, 9, 13, 15, 16]
    assert len(S17) == 8 and all((p17 - s) % p17 in S17 for s in S17)
    # Note: sqrt(k) cancels in <phi_1 | S^(1) | phi_1> = (1/k) sum_{s in S} conj(omega^s) * omega^s * omega^{-s}?
    # Wait: (S^(1) |s>) = omega^{s} |-s>, so |phi_1> = (1/sqrt(k)) sum_s omega^s |s>
    # S^(1) |phi_1> = (1/sqrt(k)) sum_s omega^{2s} |-s> = (1/sqrt(k)) sum_s omega^{-2s} |s>
    # <phi_1 | S^(1) | phi_1> = (1/k) sum_s conj(omega^s) * omega^{-2s} = (1/k) sum_s omega^{-3s} = (1/k) sum_s omega^{3s} (since S = -S)
    lhs = []
    for s in S17:
        lhs = cyc_add(lhs, zeta_pow((-3 * s) % p17, p17, phi17), phi17)
    lhs = [x * Fraction(1, 8) for x in lhs]

    Ahat_17_3 = []
    Ahat_17_1 = []
    for s in S17:
        Ahat_17_3 = cyc_add(Ahat_17_3, zeta_pow((3 * s) % p17, p17, phi17), phi17)
        Ahat_17_1 = cyc_add(Ahat_17_1, zeta_pow((1 * s) % p17, p17, phi17), phi17)
    rhs_3 = [x * Fraction(1, 8) for x in Ahat_17_3]
    rhs_1 = [x * Fraction(1, 8) for x in Ahat_17_1]
    assert lhs == rhs_3
    assert lhs != rhs_1, "prop:key unexpectedly held for Paley(17)"

    # 2. lem:formula subspace on Paley(13) at j=1
    p13 = 13
    phi13 = [Fraction(1)] * p13
    S13 = [1, 3, 4, 9, 10, 12]
    k13 = 6
    # Up to overall 1/sqrt(6) scalar (does not change linear span):
    # v_plus = (1, 1, ..., 1)
    # phi_1[s] = omega^s
    # S^(1) v_plus [s] = omega^{-s}
    phi_1 = [zeta_pow(s, p13, phi13) for s in S13]
    S_vplus = [zeta_pow((-s) % p13, p13, phi13) for s in S13]
    # C_loc (S^(1) v_plus) = (2/6)(sum_t omega^{-t}) v_plus - S_vplus
    sum_Sv = []
    for x in S_vplus:
        sum_Sv = cyc_add(sum_Sv, x, phi13)
    c_scalar = cyc_mul([Fraction(1, 3)], sum_Sv, phi13)
    C_Sv = [cyc_sub(c_scalar, S_vplus[i], phi13) for i in range(k13)]
    # Now apply S^(1): (S^(1) x)[s] = omega^{-s} * x[-s]
    idx13 = {s: i for i, s in enumerate(S13)}
    U_S_vplus = [
        cyc_mul(zeta_pow((-s) % p13, p13, phi13), C_Sv[idx13[(p13 - s) % p13]], phi13)
        for s in S13
    ]
    # Build 6 x 3 matrix [phi_1, S_vplus, U_S_vplus] and verify rank == 3 (so U_S_vplus not in span of first two)
    mat_3 = [[phi_1[r], S_vplus[r], U_S_vplus[r]] for r in range(k13)]
    assert rank_over_cyc(mat_3, p13, phi13) == 3

    # 3. Section 5 Step 1: Paley(13) S vs S' = 2*S
    S13_prime = sorted((2 * s) % p13 for s in S13)
    assert S13_prime == [2, 5, 6, 7, 8, 11]
    A_S = [[1 if ((v - u) % p13) in S13 else 0 for v in range(p13)] for u in range(p13)]
    A_Sp = [[1 if ((v - u) % p13) in S13_prime else 0 for v in range(p13)] for u in range(p13)]
    check_srg(A_S, 13, 6, 2, 3)
    check_srg(A_Sp, 13, 6, 2, 3)
    # Global quantum walk charpolys of S and S' are equal (6*U_G has spectral radius 6, 78x78)
    M_S = build_scaled_grover_walk(A_S, 6)
    M_Sp = build_scaled_grover_walk(A_Sp, 6)
    eq13, nprimes13 = charpolys_equal_over_Z(M_S, M_Sp, 6)
    assert eq13, "Paley(13) S and 2S did not have equal global charpoly"
    # Check Ahat_S(1) != Ahat_S'(1)
    Ahat_S1 = []
    for s in S13:
        Ahat_S1 = cyc_add(Ahat_S1, zeta_pow(s, p13, phi13), phi13)
    Ahat_Sp1 = []
    for s in S13_prime:
        Ahat_Sp1 = cyc_add(Ahat_Sp1, zeta_pow(s, p13, phi13), phi13)
    assert Ahat_S1 != Ahat_Sp1


def main():
    # 1. Verify paley29Graph and nonVT29Graph are srg(29, 14, 6, 7)
    A_paley = adj_from_masks(PALEY29_MASK)
    A_nonvt = adj_from_masks(NONVT29_MASK)
    check_srg(A_paley, 29, 14, 6, 7)
    check_srg(A_nonvt, 29, 14, 6, 7)

    # Check Paley(29) matches quadratic residues mod 29
    qr29 = {(x * x) % 29 for x in range(1, 29)}
    assert qr29 == {1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28}
    for u in range(29):
        for v in range(29):
            assert A_paley[u][v] == (1 if ((v - u) % 29) in qr29 else 0)

    # 2. Verify non-isomorphism & non-vertex-transitivity via hasZeroCommonNonNbrEdge
    assert has_zero_common_non_nbr_edge(A_nonvt, 9) == (2, 16)
    assert has_zero_common_non_nbr_edge(A_nonvt, 0) is None
    for v in range(29):
        assert has_zero_common_non_nbr_edge(A_paley, v) is None

    # 3. Verify chi_q(paley29Graph, lambda) == chi_q(nonVT29Graph, lambda) over Z[lambda]
    M_paley = build_scaled_grover_walk(A_paley, 14)
    M_nonvt = build_scaled_grover_walk(A_nonvt, 14)
    eq29, nprimes29 = charpolys_equal_over_Z(M_paley, M_nonvt, 14)
    assert eq29, "Quantum walk charpolys differed!"

    # 4. Verify intermediate refutations (prop:key at 17, lem:formula at 13, Sec 5 Step 1 at 13)
    verify_intermediate_counterexamples()

    print(f"ALL_CHECKS_PASSED_2604_01507 (CRT primes used for p=29: {nprimes29})")


if __name__ == "__main__":
    main()
