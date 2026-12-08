#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2609.14537 directly from main.tex (zero floats)."""

from fractions import Fraction


def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][p] * B[p][j] for p in range(k)) for j in range(n)] for i in range(m)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def det_and_inv(M):
    """Exact Gaussian elimination over Q returning (det, M_inv)."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0), None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for j in range(2 * n):
            A[col][j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(2 * n):
                    A[r][j] -= fac * A[col][j]
    inv = [row[n:] for row in A]
    return det, inv


def rank_rat(M):
    n = len(M)
    m = len(M[0])
    A = [[Fraction(M[i][j]) for j in range(m)] for i in range(n)]
    r = 0
    for col in range(m):
        piv = None
        for i in range(r, n):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][col]
        for j in range(col, m):
            A[r][j] /= pv
        for i in range(n):
            if i != r and A[i][col] != 0:
                fac = A[i][col]
                for j in range(col, m):
                    A[i][j] -= fac * A[r][j]
        r += 1
    return r


def charpoly_rat(M):
    """Exact Faddeev-LeVerrier characteristic polynomial det(xI - M) over Q: returns coeffs c[0..n]."""
    n = len(M)
    # p_n(x) = x^n + c_{n-1} x^{n-1} + ... + c_0
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    B = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        tr = sum(MB[i][i] for i in range(n))
        ck = -tr / k
        c[n - k] = ck
        if k < n:
            B = [[MB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return c


def eval_poly(c, x):
    val = Fraction(0)
    for coeff in reversed(c):
        val = val * x + coeff
    return val


def sturm_count_roots_in(c, a, b):
    """Exact Sturm sequence root count in (a, b] for squarefree or general polynomial over Q."""
    def poly_trim(p):
        p = list(p)
        while p and p[-1] == 0:
            p.pop()
        return p

    def poly_deriv(p):
        return [i * p[i] for i in range(1, len(p))]

    def poly_rem(u, v):
        u = list(u)
        while len(u) >= len(v) and u:
            d = len(u) - len(v)
            fac = u[-1] / v[-1]
            for i in range(len(v)):
                u[d + i] -= fac * v[i]
            u = poly_trim(u)
        return u

    def poly_gcd(u, v):
        while v:
            u, v = v, poly_rem(u, v)
        return u

    p = poly_trim(c)
    g = poly_gcd(p, poly_deriv(p))
    # Divide out gcd to get squarefree part (preserves distinct roots)
    # Exact polynomial division
    q = [Fraction(0)] * (len(p) - len(g) + 1)
    rem = list(p)
    while len(rem) >= len(g) and rem:
        d = len(rem) - len(g)
        fac = rem[-1] / g[-1]
        q[d] = fac
        for i in range(len(g)):
            rem[d + i] -= fac * g[i]
        rem = poly_trim(rem)
    assert not rem
    sf = poly_trim(q)

    seq = [sf, poly_deriv(sf)]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])

    def sign_changes(x):
        vals = [eval_poly(s, x) for s in seq]
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    return sign_changes(a) - sign_changes(b)


def main():
    # 1. Build counterexampleGraphY (Fin 6) with edges {0,2},{0,3},{0,5},{1,2},{1,4},{2,3}, root r=5
    AY = [[Fraction(0)] * 6 for _ in range(6)]
    for u, v in [(0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3)]:
        AY[u][v] = Fraction(1)
        AY[v][u] = Fraction(1)

    # Check controllability at r = 5: rank of walkMatrix W_Y(e_5) == 6
    cols = []
    vec = [Fraction(1 if i == 5 else 0) for i in range(6)]
    for _ in range(6):
        cols.append(vec)
        vec = mat_vec(AY, vec)
    W_Y = [[cols[c][r] for c in range(6)] for r in range(6)]
    assert rank_rat(W_Y) == 6

    detY, invY = det_and_inv(AY)
    assert detY == -1
    assert invY[5][5] == 2  # e_r^T A(Y)^{-1} e_r = 2 > 0

    # Y \ {5}
    AY_del = [row[:5] for row in AY[:5]]
    detY_del, _ = det_and_inv(AY_del)
    assert detY_del == -2

    # Check lambda_min(Y \ 5) > 1/2: no roots of charpoly(AY_del) in [-1/2, 1/2]
    cp_del = charpoly_rat(AY_del)
    assert eval_poly(cp_del, Fraction(-1, 2)) != 0
    assert sturm_count_roots_in(cp_del, Fraction(-1, 2), Fraction(1, 2)) == 0

    # shiftedPathTwoMatrix: [[1/3, 1/6], [1/6, 1/3]] (eigenvalues 1/6, 1/2)
    AX = [[Fraction(1, 3), Fraction(1, 6)], [Fraction(1, 6), Fraction(1, 3)]]
    # J_{1/6} = AY + (1/6) e_5 e_5^T
    J_16 = [[AY[i][j] + (Fraction(1, 6) if i == 5 and j == 5 else Fraction(0)) for j in range(6)] for i in range(6)]
    cp_J16 = charpoly_rat(J_16)
    # Verify J_16 has at least one root strictly inside (-1/2, 1/2):
    assert eval_poly(cp_J16, Fraction(-1, 2)) != 0 and eval_poly(cp_J16, Fraction(1, 2)) != 0
    assert sturm_count_roots_in(cp_J16, Fraction(-1, 2), Fraction(1, 2)) >= 1
    # Therefore lambda_min(A_XY) < 1/2 < lambda_min(Y \ 5), refuting Lemma 6!

    # 2. Build rooted product A_XY = AY \otimes I_2 + e_5 e_5^T \otimes AX (12x12, vertex (y, x) -> 2*y + x)
    AXY = [[Fraction(0)] * 12 for _ in range(12)]
    for y1 in range(6):
        for y2 in range(6):
            for x1 in range(2):
                for x2 in range(2):
                    val = Fraction(0)
                    if x1 == x2:
                        val += AY[y1][y2]
                    if y1 == 5 and y2 == 5:
                        val += AX[x1][x2]
                    AXY[2 * y1 + x1][2 * y2 + x2] = val

    detXY, invXY = det_and_inv(AXY)
    assert detXY != 0
    # Refutes Claim 2: (A_XY^{-1})_{(1,1), (1,0)} == 0!
    assert invXY[2 * 1 + 1][2 * 1 + 0] == 0

    # Also check Claim 2 on P_4 (1, 2) and M = [[10, 1], [1, 10]]:
    AP4 = [[Fraction(1 if abs(i - j) == 1 else 0) for j in range(4)] for i in range(4)]
    detP4, invP4 = det_and_inv(AP4)
    assert detP4 == 1 and invP4[2][1] == 0

    M = [[Fraction(10), Fraction(1)], [Fraction(1), Fraction(10)]]
    detM, invM = det_and_inv(M)
    assert detM == 99 and abs(invM[1][0]) == Fraction(1, 99) < Fraction(1, 11)

    # 3. Refute Theorem 6: pendantExtensionMatrix H_delta on 14 vertices (0..11 from A_XY, 12 = z_a, 13 = z_b)
    delta = Fraction(1, 10)
    H = [[Fraction(0)] * 14 for _ in range(14)]
    for i in range(12):
        for j in range(12):
            H[i][j] = AXY[i][j]
    ya, yb = 2 * 1 + 0, 2 * 1 + 1
    la, lb = 2 * 4 + 0, 2 * 4 + 1
    za, zb = 12, 13
    H[ya][za] = H[za][ya] = delta
    H[yb][zb] = H[zb][yb] = delta

    # Verify w_a = e_{z_a} - delta e_{l_a} and w_b = e_{z_b} - delta e_{l_b} are exact null eigenvectors!
    wa = [Fraction(0)] * 14
    wa[za] = Fraction(1)
    wa[la] = -delta
    wb = [Fraction(0)] * 14
    wb[zb] = Fraction(1)
    wb[lb] = -delta
    assert mat_vec(H, wa) == [0] * 14
    assert mat_vec(H, wb) == [0] * 14
    assert sum(wa[i] * wb[i] for i in range(14)) == 0
    # Hence |<e_{zb}, e^{-itH} e_{za}>| <= delta^2 / (1 + delta^2) for all t, delta!

    # 4. Lemma 2 (X=P_3, Y=P_2, r=0, lambda=0): phi_0(t) = t^2 - 1 is reducible over Q
    AP2 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    phi_P2 = charpoly_rat(AP2)
    assert phi_P2 == [-1, 0, 1]  # t^2 - 1 = (t - 1)(t + 1)

    print("ALL_CHECKS_PASSED_2609_14537")


if __name__ == "__main__":
    main()
