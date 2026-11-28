#!/usr/bin/env python3
"""
Standalone Zero-Dependency, Zero-Floating-Point Verifier for:
  CORE #2 (#51 ch0: C_2 wr S_3 trivial = Marcus Block-Permanent Inequality for m=3, k=2).

Prior-priority attribution:
  Marcus's block-permanent conjecture for m <= 4 blocks of arbitrary size k >= 1
  (including m=3, k=2 [#51 ch0] and m=2, k=3 [#53 ch0]) was previously proved and
  Lean-verified by Daniel Tubbenhauer (arXiv:2611.22058, Nov 2026,
  "Positivity in symmetric webs and block permanents").
  This standalone 51-term exact rational vector-norm SOS certificate provides a
  100% self-contained, zero-external-dependency proof of CORE #2 inside the
  Multilinear Mixed-Degree Walled-Brauer Schur-Complement Cone on K_{5,5}.

Uses ONLY Python 3 standard library (`fractions.Fraction`, `itertools`, `json`, etc.).
  [1/4] Recomputes H51 = C_2 wr S_3 (48 perms), verifies d_1^{H51}(A) == per(B_per(A)) on
        all 720/720 perms of S_6, and derives exact c(M) in Z for all 1,546 matchings of K_{5,5}.
  [2/4] Verifies all 51 terms of core2_exact_cert.json: strict exact rational positivity w_r > 0
        and Lemma 8.2 admissibility of every sparse entry (c, pairs, P, Q).
  [3/4] Directly expands the full 16-element (D_4 x {id, T})-average over Q (ZERO orbit
        shortcuts, ZERO floating point) and verifies exact identity on ALL 1,546/1,546 matchings.
  [4/4] Independent direct Hilbert-space tensor-norm cross-check on random complex Hermitian
        PSD 6x6 matrices A across ranks r = 1..6 via explicit Schur complement S_tilde = W^* W.
"""
import cmath
import itertools
import json
import math
import os
import random
import sys
from collections import Counter
from fractions import Fraction as F


def herm_cholesky_gram(S):
    """Given 5x5 Hermitian PSD matrix S, compute W (5x5 upper-triangular, S = W^* W)
    with columns w_0..w_4 in C^5 such that <w_a, w_b> = sum_k conj(W[k][a]) * W[k][b] = S[a][b]."""
    n = len(S)
    # Standard Hermitian Cholesky: S = L L^* -> W = L^* (so W^* W = L L^* = S? Wait:
    # (W^* W)[a, b] = sum_k conj(W[k, a]) W[k, b]. If W = L^T_conj = L^*, then W[k, a] = conj(L[a, k]),
    # so sum_k conj(W[k, a]) W[k, b] = sum_k L[a, k] conj(L[b, k]) = (L L^*)[a, b] = S[a, b]!)
    L = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = S[i][j] - sum(L[i][k] * L[j][k].conjugate() for k in range(j))
            if i == j:
                val = s.real
                if val < 1e-14:
                    L[i][j] = 0j
                else:
                    L[i][j] = complex(math.sqrt(val), 0.0)
            else:
                if abs(L[j][j]) > 1e-14:
                    L[i][j] = s / L[j][j]
                else:
                    L[i][j] = 0j
    W = [[L[a][k].conjugate() for a in range(n)] for k in range(n)]
    # Check reconstruction
    err = max(
        abs(sum(W[k][a].conjugate() * W[k][b] for k in range(n)) - S[a][b])
        for a in range(n) for b in range(n)
    )
    assert err < 1e-11, f"Cholesky reconstruction error {err}"
    return W


def eval_term_hilbert_norm_sq(S, W, tm):
    """Literally constructs psi = sum_e c_e (prod S_{j,x}) (otimes w_P) otimes (otimes conj(w_Q))
    in (C^5)^{otimes (p+q)} and returns ||psi||_2^2 >= 0."""
    p = tm["p"]
    q = tm["q"]
    dim = 5 ** (p + q)
    vec = [0j] * dim
    for e in tm["entries"]:
        coeff = complex(e["c"], 0.0)
        for jr, xr in e["pairs"]:
            coeff *= S[jr][xr]
        P = e["P"]
        Q = e["Q"]
        if p + q == 0:
            vec[0] += coeff
        else:
            # Tensor product over k_0..k_{p-1}, l_0..l_{q-1} in {0..4}
            for idx_tuple in itertools.product(range(5), repeat=p + q):
                val = coeff
                for r in range(p):
                    val *= W[idx_tuple[r]][P[r]]
                for r in range(q):
                    val *= W[idx_tuple[p + r]][Q[r]].conjugate()
                flat = 0
                for x in idx_tuple:
                    flat = flat * 5 + x
                vec[flat] += val
    return sum(v.real * v.real + v.imag * v.imag for v in vec)


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "core2_exact_cert.json"
    )
    cert = json.load(open(cert_path))
    terms = cert["terms"]
    K = len(terms)

    print("=" * 80)
    print("  ZERO-FLOATING-POINT VERIFIER: CORE #2 (#51 ch0: C_2 wr S_3 / MARCUS m=3, k=2)")
    print("=" * 80)

    # -------------------------------------------------------------------------
    # [1/4] Exact 720-perm compound identity + exact 1,546-matching target c(M)
    # -------------------------------------------------------------------------
    print("\n[1/4] Recomputing H51 = C_2 wr S_3, per(B_per), and all 1,546 K_{5,5} matchings...")
    SN = list(itertools.permutations(range(6)))
    S3 = list(itertools.permutations(range(3)))
    blocks = [(0, 1), (2, 3), (4, 5)]

    H51 = set()
    for pi in S3:
        for fl in itertools.product([(0, 1), (1, 0)], repeat=3):
            p = [0] * 6
            for a in range(3):
                p[2 * a] = 2 * pi[a] + fl[a][0]
                p[2 * a + 1] = 2 * pi[a] + fl[a][1]
            H51.add(tuple(p))
    assert len(H51) == 48

    # Verify d_1^{H51}(A) == per(B_per(A)) identically on all 720 permutations
    bper_counts = Counter()
    for pi in S3:
        # per(A[B_0, B_{pi[0]}]) * per(A[B_1, B_{pi[1]}]) * per(A[B_2, B_{pi[2]}])
        for fl in itertools.product([(0, 1), (1, 0)], repeat=3):
            p = [0] * 6
            for a in range(3):
                p[blocks[a][0]] = blocks[pi[a]][fl[a][0]]
                p[blocks[a][1]] = blocks[pi[a]][fl[a][1]]
            bper_counts[tuple(p)] += 1
    assert set(bper_counts.keys()) == H51 and all(v == 1 for v in bper_counts.values())

    # Exact integer matching polynomial for per(J_6 + (0 (+) S)) - d_1^{H51}(J_6 + (0 (+) S))
    c_M = Counter()
    for p in SN:
        if p in H51:
            continue
        edges = [(i - 1, p[i] - 1) for i in range(1, 6) if p[i] >= 1]
        for r in range(len(edges) + 1):
            for sub in itertools.combinations(edges, r):
                c_M[tuple(sorted(sub))] += 1

    all_M = []
    for m in range(6):
        for rows in itertools.combinations(range(5), m):
            for cols in itertools.permutations(range(5), m):
                all_M.append(tuple(sorted(zip(rows, cols))))
    assert len(all_M) == 1546
    n_zero = sum(1 for M in all_M if c_M[M] == 0)
    assert n_zero == 16
    print(f"  Verified |H51| = 48, d_1^H51 == per(B_per) (720/720 exact), 1,546 matchings (16 zero-RHS).")

    # -------------------------------------------------------------------------
    # [2/4] Exact positivity & Lemma 8.2 admissibility of all 51 terms
    # -------------------------------------------------------------------------
    print(f"\n[2/4] Verifying strict rational positivity & Lemma 8.2 admissibility of all {K} terms...")
    assert K == cert["K"]
    tot_entries = 0
    max_c = 0
    for r, tm in enumerate(terms):
        w = F(tm["w"])
        assert w > 0, f"Term {r} has non-positive weight {w}"
        J = tm["J"]
        p = tm["p"]
        q = tm["q"]
        assert len(J) == len(set(J)) and all(0 <= x < 5 for x in J)
        Jset = set(J)
        assert 0 <= p <= 5 - len(J) and 0 <= q <= len(J)
        assert len(tm["entries"]) > 0
        for e in tm["entries"]:
            c = e["c"]
            assert isinstance(c, int) and c != 0
            max_c = max(max_c, abs(c))
            P = e["P"]
            Q = e["Q"]
            prs = e["pairs"]
            assert len(P) == p and len(set(P)) == p and all(0 <= x < 5 and x not in Jset for x in P)
            assert len(Q) == q and len(set(Q)) == q and all(0 <= x < 5 and x in Jset for x in Q)
            js = [pr[0] for pr in prs]
            xs = [pr[1] for pr in prs]
            assert len(set(js)) == len(js) and all(x in Jset and x not in Q for x in js)
            assert len(set(xs)) == len(xs) and all(0 <= x < 5 and x not in Jset and x not in P for x in xs)
            tot_entries += 1
    print(f"  ALL {K}/{K} terms strictly positive (w_r in Q_{{>0}}) & ALL {tot_entries} entries Lemma-8.2 admissible! max|c| = {max_c}")

    # -------------------------------------------------------------------------
    # [3/4] Full 16-element (D_4 x {id, T})-average exact 1,546/1,546 check over Q
    # -------------------------------------------------------------------------
    print("\n[3/4] Expanding full 16-element (D_4 x {id, T})-average over Q (ZERO shortcuts, ZERO FP)...")
    D4 = []
    for sw in (False, True):
        for f1 in ((1, 2), (2, 1)):
            for f2 in ((3, 4), (4, 3)):
                g = [0] * 5
                if not sw:
                    g[1], g[2], g[3], g[4] = f1[0], f1[1], f2[0], f2[1]
                else:
                    g[1], g[2], g[3], g[4] = f2[0], f2[1], f1[0], f1[1]
                D4.append(tuple(g))
    assert len(D4) == 8

    def act(g, tr, M):
        if not tr:
            return tuple(sorted((g[u], g[v]) for u, v in M))
        return tuple(sorted((g[v], g[u]) for u, v in M))

    raw_acc = Counter()
    for tm in terms:
        w = F(tm["w"])
        p = tm["p"]
        q = tm["q"]
        entries = tm["entries"]
        loc = Counter()
        for a in entries:
            ca = a["c"]
            rev_a = [(x, j) for j, x in a["pairs"]]
            Pa = a["P"]
            Qa = a["Q"]
            for b in entries:
                M = tuple(sorted(
                    rev_a
                    + [(pr[0], pr[1]) for pr in b["pairs"]]
                    + [(Pa[k], b["P"][k]) for k in range(p)]
                    + [(b["Q"][k], Qa[k]) for k in range(q)]
                ))
                # Explicit matching sanity check: distinct rows and distinct cols!
                assert len({u for u, _ in M}) == len(M) and len({v for _, v in M}) == len(M)
                loc[M] += ca * b["c"]
        for M, cnt in loc.items():
            raw_acc[M] += w * cnt

    avg = Counter()
    inv16 = F(1, 16)
    for M, val in raw_acc.items():
        v16 = val * inv16
        for g in D4:
            for tr in (False, True):
                avg[act(g, tr, M)] += v16

    for M in all_M:
        assert avg[M] == F(c_M[M]), f"Mismatch on {M}: got {avg[M]}, expected {c_M[M]}"
    assert set(avg.keys()).issubset(set(all_M)) or all(avg[M] == 0 for M in avg if M not in set(all_M))
    print("  ALL 1,546 / 1,546 matchings of K_{5,5} MATCHED IDENTICALLY OVER Q (ZERO ERROR)!")

    # -------------------------------------------------------------------------
    # [4/4] Independent Direct Hilbert-Space + Original 6x6 PSD Matrix Cross-Check
    # -------------------------------------------------------------------------
    print("\n[4/4] Independent direct Hilbert-space tensor-norm cross-check on complex PSD 6x6 matrices (ranks 1..6)...")
    rng = random.Random(20261127)
    max_rel_err = 0.0
    for rk in (1, 2, 3, 4, 5, 6):
        # Generate random complex Hermitian PSD 6x6 matrix A = U^* U in U (all A_{i,0} != 0)
        U = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(6)] for _ in range(rk)]
        # Make column 0 have strong overlap with others so A_{i,0} != 0 cleanly
        for i in range(6):
            U[0][i] += 1.5
        A = [[sum(U[k][i].conjugate() * U[k][j] for k in range(rk)) for j in range(6)] for i in range(6)]

        perA = sum(math.prod(A[i][p[i]] for i in range(6)) for p in SN).real
        # Compute per(B_per(A)) directly via 3x3 permanent of 2x2 block permanents!
        Bper = [
            [
                A[2 * I][2 * J] * A[2 * I + 1][2 * J + 1] + A[2 * I][2 * J + 1] * A[2 * I + 1][2 * J]
                for J in range(3)
            ]
            for I in range(3)
        ]
        perB = sum(Bper[0][pi[0]] * Bper[1][pi[1]] * Bper[2][pi[2]] for pi in S3).real

        # Schur complement + diagonal rescaling (Lemma 8.1)
        sq0 = math.sqrt(A[0][0].real)
        v = [A[i][0] / sq0 for i in range(6)]
        scale = math.prod(abs(x) ** 2 for x in v)
        lhs = (perA - perB) / scale

        St = [
            [(A[a + 1][b + 1] - v[a + 1] * v[b + 1].conjugate()) / (v[a + 1] * v[b + 1].conjugate()) for b in range(5)]
            for a in range(5)
        ]

        # Evaluate literal Hilbert-space SOS averaged over D_4 x {id, T}
        rhs_tot = 0.0
        for g in D4:
            for tr in (False, True):
                if not tr:
                    S_gt = [[St[g[a]][g[b]] for b in range(5)] for a in range(5)]
                else:
                    S_gt = [[St[g[b]][g[a]] for b in range(5)] for a in range(5)]
                W_gt = herm_cholesky_gram(S_gt)
                for tm in terms:
                    wf = float(F(tm["w"]))
                    nsq = eval_term_hilbert_norm_sq(S_gt, W_gt, tm)
                    assert nsq >= -1e-15
                    rhs_tot += wf * nsq
        rhs = rhs_tot / 16.0
        rel_err = abs(lhs - rhs) / (1.0 + abs(lhs))
        max_rel_err = max(max_rel_err, rel_err)
        print(f"  rank={rk}: (per-perB)/scale = {lhs:.10e}, SOS = {rhs:.10e}, rel_err = {rel_err:.3e}")
        assert rel_err < 1e-10, f"Hilbert check failed at rank {rk}: {rel_err}"

    print(f"\n  ALL 6/6 complex PSD rank tests PASSED! max rel err = {max_rel_err:.3e}")
    print("\n" + "=" * 80)
    print("  ALL CHECKS PASSED! CORE #2 (#51 ch0: MARCUS m=3, k=2) 100% SELF-CONTAINED CERTIFIED!")
    print("=" * 80)


if __name__ == "__main__":
    main()