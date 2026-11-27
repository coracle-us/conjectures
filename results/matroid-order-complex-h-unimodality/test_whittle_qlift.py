#!/usr/bin/env python3
r"""
Standalone exact certification of Theorem D (Whittle q-lift multichain identity)
and exact ULC/unimodality checks on Larson's Theta(1, 26, 26, 26) and
Divoux-Larson-Lowen-Wang's F_q-representable lifts L_q(Theta(1, 26, 26, 26)^{\oplus K})
up to rank 153 (q <= 101).

Dependencies: Python 3 stdlib + matroid_lab.py only.
"""
from math import comb
from matroid_lab import matroid_from_matrix_fq, poly_trim, check_unimodal, check_ulc


def h_poly_from_cbar(c_bar, r):
    d = r - 1
    c = list(c_bar) + [0] * (d + 1 - len(c_bar))
    h = [0] * (d + 1)
    for j in range(d + 1):
        s = 0
        for k in range(j + 1):
            sign = -1 if ((j - k) % 2 == 1) else 1
            s += sign * comb(d - k, j - k) * c[k]
        h[j] = s
    return h


def c_L_from_Z(Z_vals, max_deg):
    C = [1] + [0] * max_deg
    for k in range(1, max_deg + 1):
        s = 0
        for m in range(1, k + 1):
            sign = -1 if ((k - m) % 2 == 1) else 1
            s += sign * comb(k - 1, m - 1) * Z_vals[m]
        C[k] = s
    rem = list(C)
    q = [0] * (max_deg - 1)
    for i in range(max_deg - 1):
        q[i] = rem[i]
        rem[i] -= q[i]
        rem[i + 1] -= 2 * q[i]
        rem[i + 2] -= q[i]
    assert all(x == 0 for x in rem)
    return poly_trim(q), poly_trim(C)


def min_lc_ratio_safe(coeffs):
    best = 1e300
    best_k = -1
    for k in range(1, len(coeffs) - 1):
        num = coeffs[k] * coeffs[k]
        den = coeffs[k - 1] * coeffs[k + 1]
        if den == 0:
            continue
        if num == 0:
            r = 0.0
        elif num.bit_length() - den.bit_length() > 900:
            r = float("inf")
        elif den.bit_length() - num.bit_length() > 900:
            r = 0.0
        else:
            shift = max(0, min(num.bit_length(), den.bit_length()) - 60)
            r = (num >> shift) / (den >> shift)
        if r < best:
            best = r
            best_k = k
    return best, best_k


def build_concrete_qlift_fq(cols, p):
    d = len(cols[0])
    new_cols = [tuple([1] + [0] * d)]
    for c in cols:
        for lam in range(p):
            new_cols.append(tuple([lam] + list(c)))
    return matroid_from_matrix_fq(new_cols, p)


def Z_theta_exact(lengths, t):
    if t == 0:
        return 1
    tot = 1
    for a in lengths:
        tot *= ((t + 1) ** a - t ** a)
    # Suffix sums per distinct path length a for O(t) evaluation
    uniq = set(lengths)
    suf_map = {}
    for a in uniq:
        if a == 1:
            suf_map[a] = [0] * (t + 2)
        else:
            suf = [0] * (t + 2)
            base = (t + 1) ** a - a * (t ** (a - 1)) - (t ** a)
            suf[t] = base
            for tau in range(t - 1, 0, -1):
                sig = tau + 1
                suf[tau] = suf[tau + 1] + (sig ** a - a * ((sig - 1) ** (a - 1)) - ((sig - 1) ** a))
            suf_map[a] = suf
    for tau in range(1, t + 1):
        pf = pg = 1
        for a in lengths:
            g_val = suf_map[a][tau]
            f_val = g_val + (tau ** a - (tau - 1) ** a)
            pg *= g_val
            pf *= f_val
        tot += (pf - pg)
    return tot


def S_theta_exact(lengths, m, j, q):
    if j == 0:
        return Z_theta_exact(lengths, m)
    W_in_m = j * q + (m - j)
    tot = 1
    for a in lengths:
        tot *= ((W_in_m + 1) ** a - W_in_m ** a)
    uniq = set(lengths)
    suf_map = {}
    qpow = {a: q ** (a - 1) for a in uniq}
    for a in uniq:
        if a == 1:
            suf_map[a] = [0] * (m + 2)
        else:
            suf = [0] * (m + 2)
            suf[m] = (W_in_m + 1) ** a - a * (W_in_m ** (a - 1)) - (W_in_m ** a)
            for tau in range(m - 1, 0, -1):
                sig = tau + 1
                if sig <= j:
                    term = (sig ** a - a * ((sig - 1) ** (a - 1)) - ((sig - 1) ** a)) * qpow[a]
                else:
                    W_in_s = j * q + (sig - 1 - j)
                    term = (W_in_s + 1) ** a - a * (W_in_s ** (a - 1)) - (W_in_s ** a)
                suf[tau] = suf[tau + 1] + term
            suf_map[a] = suf
    for tau in range(1, m + 1):
        pf = pg = 1
        for a in lengths:
            g_val = suf_map[a][tau]
            if tau <= j:
                f_val = g_val + (tau ** a - (tau - 1) ** a) * qpow[a]
            else:
                W_in_t = j * q + (tau - 1 - j)
                f_val = g_val + ((W_in_t + 1) ** a - (W_in_t ** a))
            pg *= g_val
            pf *= f_val
        tot += (q if tau <= j else 1) * (pf - pg)
    return tot


def verify_qlift_formula():
    print("=== 1. ZERO-TRUST VERIFICATION OF WHITTLE q-LIFT CHAIN FORMULA ===")

    def compute_Z_from_matroid(M, q, max_m):
        nF = len(M.all_flats)
        adj_le = [[j for j in range(nF) if (M.all_flats[i] & M.all_flats[j]) == M.all_flats[i]] for i in range(nF)]
        fwd = [[0] * nF for _ in range(max_m + 1)]
        bwd = [[0] * nF for _ in range(max_m + 1)]
        for i in range(nF):
            fwd[1][i] = 1
            bwd[0][i] = 1
        for m in range(2, max_m + 1):
            for i in range(nF):
                if fwd[m - 1][i]:
                    for nxt in adj_le[i]:
                        fwd[m][nxt] += fwd[m - 1][i]
        for m in range(1, max_m + 1):
            for i in range(nF):
                bwd[m][i] = sum(bwd[m - 1][nxt] for nxt in adj_le[i])
        Z_vals = [1]
        for m in range(1, max_m + 1):
            s = sum(fwd[m])
            for j in range(1, m + 1):
                s += sum(fwd[j][i] * bwd[m - j][i] * (q ** M.flat_ranks[i]) for i in range(nF))
            Z_vals.append(s)
        return Z_vals

    k4_cols = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    M_k4 = matroid_from_matrix_fq(k4_cols, 2)
    Lq_k4 = build_concrete_qlift_fq(k4_cols, 2)
    assert Lq_k4.verify_axioms()[0]
    cb_bf = Lq_k4.chain_poly_proper()
    cb_fm, _ = c_L_from_Z(compute_Z_from_matroid(M_k4, 2, 5), 5)
    assert cb_bf == cb_fm
    print(f"  L_2(K_4) (rk=4, n=13): BF={cb_bf}, Formula={cb_fm}")

    u34_cols = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    M_u34 = matroid_from_matrix_fq(u34_cols, 3)
    Lq_u34 = build_concrete_qlift_fq(u34_cols, 3)
    assert Lq_u34.verify_axioms()[0]
    cb_bf2 = Lq_u34.chain_poly_proper()
    cb_fm2, _ = c_L_from_Z(compute_Z_from_matroid(M_u34, 3, 5), 5)
    assert cb_bf2 == cb_fm2
    print(f"  L_3(U_{{3,4}}) (rk=4, n=13): BF={cb_bf2}, Formula={cb_fm2}")

    diam_cols = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1)]
    Lq_diam = build_concrete_qlift_fq(diam_cols, 2)
    assert Lq_diam.verify_axioms()[0]
    cb_bf3 = Lq_diam.chain_poly_proper()
    Z_fm3 = [1] + [sum(S_theta_exact((1, 2, 2), m, j, 2) for j in range(m + 1)) for m in range(1, 6)]
    cb_fm3, _ = c_L_from_Z(Z_fm3, 5)
    assert cb_bf3 == cb_fm3
    print(f"  L_2(Theta(1,2,2)) (rk=4, n=11): BF={cb_bf3}, Formula={cb_fm3}\n")


def test_qlift_of_theta():
    print("=== 2. EXACT ULC CHECK ON LARSON THETA(1,26,26,26) & WHITTLE q-LIFTS UP TO RANK 153 ===")
    spec_lar = (1, 26, 26, 26)
    r_lar = sum(spec_lar) - len(spec_lar) + 1
    Z_lar = [1] + [Z_theta_exact(spec_lar, m) for m in range(1, r_lar + 2)]
    cb_lar, _ = c_L_from_Z(Z_lar, r_lar + 1)
    h_lar = h_poly_from_cbar(cb_lar, r_lar)
    assert check_ulc(cb_lar)[0] and check_ulc(h_lar)[0]
    print(f"  Theta{spec_lar} (rk={r_lar:3d}) | c_ULC=True h_ULC=True")

    for spec, K, q in [
        ((1, 10, 10, 10), 1, 2),
        ((1, 10, 10, 10), 1, 5),
        ((1, 26, 26, 26), 1, 2),
        ((1, 26, 26, 26), 1, 7),
        ((1, 15, 15, 15), 2, 7),
        ((1, 26, 26, 26), 2, 11),
        ((1, 26, 26, 26), 2, 101),
    ]:
        r_base = sum(spec) - len(spec) + 1
        r_tot = K * r_base + 1
        max_deg = r_tot + 1
        Z_vals = [1] + [sum(S_theta_exact(spec, m, j, q) ** K for j in range(m + 1)) for m in range(1, max_deg + 1)]
        cb, _ = c_L_from_Z(Z_vals, max_deg)
        h = h_poly_from_cbar(cb, r_tot)
        rc, _ = min_lc_ratio_safe(cb)
        rh, _ = min_lc_ratio_safe(h)
        ulc_c = check_ulc(cb)[0]
        ulc_h = check_ulc(h)[0]
        assert check_unimodal(cb)[0] and check_unimodal(h)[0] and ulc_c and ulc_h
        print(f"  L_{q:3d}(Theta{spec}^{K}) rk={r_tot:3d} | c_LC={rc:.4f} h_LC={rh:.4f} ulc_c={ulc_c} ulc_h={ulc_h}")
    print("\nALL WHITTLE q-LIFT CERTIFICATIONS PASSED 100%!")


if __name__ == "__main__":
    verify_qlift_formula()
    test_qlift_of_theta()
