#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cassert>
#include <iomanip>
#include <thread>
#include <atomic>
#include <string>

// ============================================================================
// 100% EXACT INTEGER-INTERVAL (FIXED-POINT Q30 WITH __int128) 4D CERTIFIER
// FOR THE STRONGER SINGLE-TERM GYIRES INEQUALITY AT n = 4:
//     32 * per(A)^2 - 3 * per(A A^T) > 0
// ON ALL OF OMEGA_4 \ { ||A - J_4||_F^2 <= 9/20 }.
//
// ZERO FLOATING-POINT ARITHMETIC ANYWHERE IN THE CERTIFICATION!
// (std::chrono wall-clock timing is purely for printing elapsed seconds.)
// Fixed-point scale: SCALE = 2^30 = 1,073,741,824.
// Every real value x is represented by integers [lo, hi] such that
//     lo / SCALE <= x <= hi / SCALE.
// ============================================================================

using i64 = int64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int SHIFT = 30;
static constexpr i64 SCALE = (1LL << SHIFT);

// Exact floor(num / den) for den > 0, with postcondition check.
static inline i64 div_floor(i128 num, i128 den) {
    assert(den > 0);
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    assert(q >= INT64_MIN / 4 && q <= INT64_MAX / 4);
    assert(q * den <= num && (q + 1) * den > num);
    return (i64)q;
}

// Exact ceil(num / den) for den > 0, with postcondition check.
static inline i64 div_ceil(i128 num, i128 den) {
    assert(den > 0);
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    assert(q >= INT64_MIN / 4 && q <= INT64_MAX / 4);
    assert(q * den >= num && (q - 1) * den < num);
    return (i64)q;
}

static inline i64 rat_lo(i64 p, i64 q) { return div_floor((i128)p * SCALE, q); }
static inline i64 rat_hi(i64 p, i64 q) { return div_ceil((i128)p * SCALE, q); }
static inline i64 mul_lo(i64 a, i64 b) { return div_floor((i128)a * b, SCALE); }
static inline i64 mul_hi(i64 a, i64 b) { return div_ceil((i128)a * b, SCALE); }

// Exact integer floor(sqrt(n)) for u128 n, self-checked on every call.
static inline u128 isqrt128(u128 n) {
    if (n == 0) return 0;
    int bits = 0;
    u128 tmp = n;
    while (tmp > 0) { tmp >>= 1; bits++; }
    u128 x = (u128)1 << ((bits + 1) / 2);
    while (true) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    assert(x * x <= n && (x + 1) * (x + 1) > n);
    return x;
}

// Directed-rounded square roots in Q30:
//   sqrt_lo(a) / SCALE <= sqrt(a / SCALE) <= sqrt_hi(a) / SCALE
static inline i64 sqrt_lo(i64 a) {
    if (a <= 0) return 0;
    u128 target = (u128)a * (u128)SCALE;
    u128 r = isqrt128(target);
    assert(r * r <= target);
    return (i64)r;
}

static inline i64 sqrt_hi(i64 a) {
    if (a <= 0) return 0;
    u128 target = (u128)a * (u128)SCALE;
    u128 r = isqrt128(target);
    if (r * r < target) r++;
    assert(r * r >= target);
    return (i64)r;
}

struct Iv { i64 lo, hi; };

// Lemma L3: Upper bound on q*(R) at a Q30 point R in [0, SCALE].
static inline i64 q_star_pt_hi(i64 R) {
    if (R <= 0 || R >= SCALE) return 0;
    if (3 * (i128)R <= SCALE) return div_ceil((i128)R * R, 3 * (i128)SCALE);
    if (2 * (i128)R <= SCALE) {
        i64 t2 = 6 * R - 2 * SCALE;
        assert(t2 >= 0);
        i64 t_hi = sqrt_hi(t2);
        i64 t3_hi = mul_hi(t2, t_hi);
        i64 t4_hi = mul_hi(t2, t2);
        return div_ceil(16 * (i128)SCALE + 8 * (i128)t3_hi + 3 * (i128)t4_hi, 432);
    }
    i64 d = SCALE - R;
    return div_ceil((i128)d * d, 4 * (i128)SCALE);
}

// Upper bound on max_{R in [Rlo, Rhi]} q*(R).
// Uses strict monotonicity of q*: increasing on [0, 1/2], decreasing on [1/2, 1], max 1/16 at 1/2.
static inline i64 q_star_iv_hi(i64 Rlo, i64 Rhi) {
    Rlo = std::max<i64>(0, Rlo);
    Rhi = std::min<i64>(SCALE, Rhi);
    if (Rlo > Rhi) return 0;
    i64 half = SCALE / 2;
    if (Rhi <= half) return q_star_pt_hi(Rhi);
    if (Rlo >= half) return q_star_pt_hi(Rlo);
    return SCALE / 16; // Exact: 1/16 = 2^26 / 2^30.
}

// Lower bound on s_min(R) = sqrt(R^2 - 2 q*(R)) at a Q30 point R in [0, SCALE].
// Since s_min(R) is strictly increasing on [0, 1] (Lemma L3), s_min(R) >= s_min_pt_lo(Rlo).
static inline i64 s_min_pt_lo(i64 R) {
    if (R <= 0) return 0;
    i64 diff = mul_lo(R, R) - 2 * q_star_pt_hi(R);
    return (diff <= 0) ? 0 : sqrt_lo(diff);
}

// Upper bound on u_max(s) = max { sum lambda_i^2 : lambda in [0,1]^3, sum lambda_i = s }.
// Strictly increasing in s on [0, 3].
static inline i64 u_max_pt_hi(i64 s) {
    if (s <= SCALE) return mul_hi(s, s);
    if (s <= 2 * SCALE) { i64 d = s - SCALE; return SCALE + mul_hi(d, d); }
    i64 d = s - 2 * SCALE;
    return 2 * SCALE + mul_hi(d, d);
}

// Lemma L5(c): Coupled row-vector Cauchy-Schwarz upper bound on Q(Y).
// Q(Y) <= (R1^2 + R2^2 + R3^2)/2 + g(s1, s2, s3), where
//   g(s1, s2, s3) = -(s1^2 + s2^2 + s3^2)/2 + s1*s2 + s1*s3 + s2*s3
// on the box [L0, U0] x [L1, U1] x [L2, U2] containing [s_min(R_i), R_i].
// Maximum of g over any box in R_{>=0}^3 is always attained on one of its 12 edges.
static inline i64 max_Q_coupled_hi(Iv A, Iv B, Iv C) {
    i64 L[3] = { s_min_pt_lo(A.lo), s_min_pt_lo(B.lo), s_min_pt_lo(C.lo) };
    i64 U[3] = { A.hi, B.hi, C.hi };
    i64 Dh_hi = div_ceil((i128)A.hi * A.hi + (i128)B.hi * B.hi + (i128)C.hi * C.hi, 2 * (i128)SCALE);

    auto evalF_hi = [&](i64 s0, i64 s1, i64 s2) -> i64 {
        i128 quad = -(i128)s0 * s0 - (i128)s1 * s1 - (i128)s2 * s2
                    + 2 * (i128)s0 * s1 + 2 * (i128)s0 * s2 + 2 * (i128)s1 * s2;
        return Dh_hi + div_ceil(quad, 2 * (i128)SCALE);
    };

    i64 best = INT64_MIN / 4;
    for (int k = 0; k < 3; ++k) {
        int o1 = (k + 1) % 3, o2 = (k + 2) % 3;
        i64 bs1[2] = {L[o1], U[o1]}, bs2[2] = {L[o2], U[o2]};
        for (i64 b1 : bs1) {
            for (i64 b2 : bs2) {
                i64 sv[3];
                sv[o1] = b1;
                sv[o2] = b2;
                sv[k] = std::clamp(b1 + b2, L[k], U[k]);
                best = std::max(best, evalF_hi(sv[0], sv[1], sv[2]));
                sv[k] = L[k];
                best = std::max(best, evalF_hi(sv[0], sv[1], sv[2]));
                sv[k] = U[k];
                best = std::max(best, evalF_hi(sv[0], sv[1], sv[2]));
            }
        }
    }
    return best;
}

// Lemma L6(a): Exact upper bound on
//   Phi_1(s, Cmin, Cmax) = max { sum q*(C_j) : C_j in [Cmin, Cmax], sum C_j = s }
// over s in [slo, shi], Cmin >= Cmin_lo, Cmax <= Cmax_hi.
// Returns -1 iff the feasible set is mathematically empty (no triple exists).
static inline i64 Phi1_range_hi(i64 slo, i64 shi, i64 Cmin_lo, i64 Cmax_hi) {
    if (Cmin_lo > Cmax_hi || 3 * (i128)Cmin_lo > shi || 3 * (i128)Cmax_hi < slo) return -1;

    struct BP { i64 lo, hi, qhi; };
    BP bps[4];
    int np = 0;
    bps[np++] = {Cmin_lo, Cmin_lo, q_star_pt_hi(Cmin_lo)};
    i64 t3_lo = rat_lo(1, 3), t3_hi = rat_hi(1, 3);
    if (t3_hi > Cmin_lo && t3_lo < Cmax_hi)
        bps[np++] = {std::max(Cmin_lo, t3_lo), std::min(Cmax_hi, t3_hi), rat_hi(1, 27)};
    i64 half = SCALE / 2;
    if (half > Cmin_lo && half < Cmax_hi)
        bps[np++] = {half, half, SCALE / 16};
    if (Cmax_hi > Cmin_lo)
        bps[np++] = {Cmax_hi, Cmax_hi, q_star_pt_hi(Cmax_hi)};

    i64 best = -1;
    for (int i = 0; i < np; ++i) {
        for (int j = i; j < np; ++j) {
            i64 ilo = std::max(Cmin_lo, slo - bps[i].hi - bps[j].hi);
            i64 ihi = std::min(Cmax_hi, shi - bps[i].lo - bps[j].lo);
            if (ilo <= ihi) {
                i64 val = bps[i].qhi + bps[j].qhi + q_star_iv_hi(ilo, ihi);
                if (val > best) best = val;
            }
        }
    }
    return best;
}

// Lemma L8: Sound Abel-summation upper bound on
//   T_off(Z) <= w_d * d^2 + w_e * e^2 + w_f * f^2,
// where 0 <= d^2 <= Ud, 0 <= e^2 <= Ue, 0 <= f^2 <= Uf, and d^2 + e^2 + f^2 = K/2.
static inline i64 max_T_off_hi(Iv A, Iv B, Iv C, Iv K, i64 Ud, i64 Ue, i64 Uf) {
    i64 Wd = div_ceil(C.hi, 2) - div_floor(3 * ((i128)A.lo * A.lo + (i128)B.lo * B.lo), 4 * (i128)SCALE);
    i64 We = div_ceil(B.hi, 2) - div_floor(3 * ((i128)A.lo * A.lo + (i128)C.lo * C.lo), 4 * (i128)SCALE);
    i64 Wf = div_ceil(A.hi, 2) - div_floor(3 * ((i128)B.lo * B.lo + (i128)C.lo * C.lo), 4 * (i128)SCALE);

    std::array<std::pair<i64, i64>, 3> it = {{{Wd, Ud}, {We, Ue}, {Wf, Uf}}};
    std::sort(it.begin(), it.end(), [](const auto& x, const auto& y) { return x.first > y.first; });

    i64 Slo = div_floor(K.lo, 2);
    i64 Shi = div_ceil(K.hi, 2);
    i64 d12 = it[0].first - it[1].first; // >= 0
    i64 d23 = it[1].first - it[2].first; // >= 0
    i64 W3  = it[2].first;
    i64 cap1  = std::min(it[0].second, Shi);
    i64 cap12 = std::min(it[0].second + it[1].second, Shi);
    i64 s3    = (W3 >= 0) ? Shi : Slo;

    return mul_hi(d12, cap1) + mul_hi(d23, cap12) + mul_hi(W3, s3);
}

struct Box4 { Iv a, b, c, K; };

enum class BoxStatus { CERTIFIED, INFEASIBLE, UNCERTAIN };

static const i64 S0_LO = rat_lo(9, 20); // floor(9/20 * 2^30) <= 9/20 (covers ALL s >= 9/20!)

// Domain tightening using ONLY necessary inequalities of feasible (a, b, c, K) with s >= 9/20.
static bool tighten4(Box4& box) {
    for (int it = 0; it < 6; ++it) {
        box.a.lo = std::max<i64>(0, box.a.lo); box.a.hi = std::min<i64>(SCALE, box.a.hi);
        box.b.lo = std::max<i64>(0, box.b.lo); box.b.hi = std::min<i64>(SCALE, box.b.hi);
        box.c.lo = std::max<i64>(0, box.c.lo); box.c.hi = std::min<i64>(SCALE, box.c.hi);
        box.K.lo = std::max<i64>(0, box.K.lo);

        box.a.lo = std::max(box.a.lo, box.b.lo);
        box.b.hi = std::min(box.b.hi, box.a.hi);
        box.b.lo = std::max(box.b.lo, box.c.lo);
        box.c.hi = std::min(box.c.hi, box.b.hi);
        if (box.a.lo > box.a.hi || box.b.lo > box.b.hi || box.c.lo > box.c.hi) return false;

        i64 shi = box.a.hi + box.b.hi + box.c.hi;
        if (shi < S0_LO) return false;
        box.a.lo = std::max(box.a.lo, S0_LO - box.b.hi - box.c.hi);
        box.b.lo = std::max(box.b.lo, S0_LO - box.a.hi - box.c.hi);
        box.c.lo = std::max(box.c.lo, S0_LO - box.a.hi - box.b.hi);
        if (box.a.lo > box.a.hi || box.b.lo > box.b.hi || box.c.lo > box.c.hi) return false;

        i64 Ud = std::min(mul_hi(box.a.hi, box.b.hi), mul_hi(SCALE - box.a.lo, SCALE - box.b.lo));
        i64 Ue = std::min(mul_hi(box.a.hi, box.c.hi), mul_hi(SCALE - box.a.lo, SCALE - box.c.lo));
        i64 Uf = std::min(mul_hi(box.b.hi, box.c.hi), mul_hi(SCALE - box.b.lo, SCALE - box.c.lo));
        i64 Dlo = mul_lo(box.a.lo, box.a.lo) + mul_lo(box.b.lo, box.b.lo) + mul_lo(box.c.lo, box.c.lo);
        i64 um_hi = u_max_pt_hi(box.a.hi + box.b.hi + box.c.hi);
        box.K.hi = std::min(box.K.hi, std::min(2 * (Ud + Ue + Uf), um_hi - Dlo));
        if (box.K.lo > box.K.hi) return false;
    }
    return true;
}

// Lemma L6(b): Coupled column-penalty upper bound on (3/8)*Q_col(Y) - (1/4)*per(Y).
// Returns false iff the column-norm polytope is proved empty (box infeasible).
static inline bool col_penalty_hi(Iv s, Iv u, i64 cub_base_lo, i64 Cmax_hi, i64& pen_out) {
    i64 qcol0 = Phi1_range_hi(s.lo, s.hi, 0, Cmax_hi);
    if (qcol0 < 0) return false;
    i64 Qcol_unc = std::min(div_ceil(u.hi, 3), qcol0);
    i64 pen_simple = div_ceil(3 * (i128)Qcol_unc, 8) - cub_base_lo;
    if (cub_base_lo >= 0) {
        pen_out = pen_simple;
        return true;
    }

    i64 h_hi = -cub_base_lo; // > 0
    i64 s2_hi = mul_hi(s.hi, s.hi);
    constexpr int M = 16;
    i64 worst_pen = INT64_MIN / 4;
    bool any_feasible = false;

    for (int k = 1; k <= M + 1; ++k) {
        i64 r_prev = div_floor((i128)(k - 1) * h_hi, M);
        i64 r_cur  = (k <= M) ? div_ceil((i128)k * h_hi, M) : h_hi;
        i64 cmin1 = (u.hi > 0) ? div_floor(24 * (i128)r_prev * r_prev, u.hi) : 0;
        i64 cmin2 = (s2_hi > 0) ? div_floor(48 * (i128)r_prev * r_prev, s2_hi) : 0;
        i64 cmin_lo = std::max(cmin1, cmin2);

        i64 qcol_k = Phi1_range_hi(s.lo, s.hi, cmin_lo, Cmax_hi);
        if (qcol_k < 0) continue;
        any_feasible = true;
        qcol_k = std::min(qcol_k, div_ceil(u.hi, 3));
        i64 pen_k = div_ceil(3 * (i128)qcol_k, 8) + r_cur;
        if (pen_k > worst_pen) worst_pen = pen_k;
    }
    if (!any_feasible) return false;
    pen_out = std::min(pen_simple, worst_pen);
    return true;
}

static BoxStatus certify_box(const Box4& box, i64& gap_lo_out) {
    Iv s = {box.a.lo + box.b.lo + box.c.lo, box.a.hi + box.b.hi + box.c.hi};
    Iv D = {
        mul_lo(box.a.lo, box.a.lo) + mul_lo(box.b.lo, box.b.lo) + mul_lo(box.c.lo, box.c.lo),
        mul_hi(box.a.hi, box.a.hi) + mul_hi(box.b.hi, box.b.hi) + mul_hi(box.c.hi, box.c.hi)
    };
    i64 um_hi = u_max_pt_hi(s.hi);
    Iv u = {
        std::max(D.lo + box.K.lo, div_floor((i128)s.lo * s.lo, 3 * (i128)SCALE)),
        std::min(D.hi + box.K.hi, um_hi)
    };
    if (u.lo > u.hi) return BoxStatus::INFEASIBLE;

    i64 Ud = std::min(mul_hi(box.a.hi, box.b.hi), mul_hi(SCALE - box.a.lo, SCALE - box.b.lo));
    i64 Ue = std::min(mul_hi(box.a.hi, box.c.hi), mul_hi(SCALE - box.a.lo, SCALE - box.c.lo));
    i64 Uf = std::min(mul_hi(box.b.hi, box.c.hi), mul_hi(SCALE - box.b.lo, SCALE - box.c.lo));

    // 1. Upper bound on P(Z) = per(A A^T) (Lemmas L7 & L8)
    i64 s2_lo = mul_lo(s.lo, s.lo);
    i64 s2_hi = mul_hi(s.hi, s.hi);
    i64 u2_hi = mul_hi(u.hi, u.hi);
    i64 s2mu_lo = std::max<i64>(0, s2_lo - u.hi);
    i64 poly_hi = 3 * u2_hi - mul_lo(s2mu_lo, s2mu_lo);

    i64 abc_hi = mul_hi(mul_hi(box.a.hi, box.b.hi), box.c.hi);
    i64 det1 = abc_hi;
    i64 sm1_max = std::max(std::abs(s.lo - SCALE), std::abs(s.hi - SCALE));
    i64 det2_raw = div_ceil((i128)mul_hi(sm1_max, sm1_max) + SCALE - u.lo, 2);
    if (det2_raw < 0) return BoxStatus::INFEASIBLE; // det(Z) >= 0 impossible!
    i64 det2 = det2_raw;

    i64 d2_lo = std::max<i64>(0, div_floor(3 * (i128)u.lo - s2_hi, 2));
    i64 d_lo = sqrt_lo(d2_lo);
    i64 det3 = (d_lo >= s.hi)
        ? 0
        : div_ceil((i128)mul_hi(s.hi - d_lo, s.hi - d_lo) * (s.hi + 2 * d_lo), 27 * (i128)SCALE);
    i64 det_hi = std::min({det1, det2, det3});

    i64 Toff_hi = max_T_off_hi(box.a, box.b, box.c, box.K, Ud, Ue, Uf);
    i64 pZ_hi = rat_hi(3, 32)
              + div_ceil(u.hi, 16)
              + div_ceil(poly_hi, 32)
              + div_ceil((i128)(SCALE + s.hi) * det_hi, 4 * (i128)SCALE)
              + Toff_hi;

    // 2. Lower bound on L = per(A) (Lemmas L4, L5, L6)
    i64 cub1_lo = -sqrt_hi(div_ceil(abc_hi, 12));
    i64 half = SCALE / 2;
    i64 cub2_lo;
    if (s.hi <= half) cub2_lo = div_floor((i128)mul_lo(s.hi, s.hi) - s.hi, 24);
    else if (s.lo >= half) cub2_lo = div_floor((i128)mul_lo(s.lo, s.lo) - s.lo, 24);
    else cub2_lo = rat_lo(-1, 96);
    i64 cub_lo = std::max(cub1_lo, cub2_lo);

    i64 base_L = rat_lo(3, 32) + div_floor(s.lo, 16) + div_floor(s2_lo, 32) + div_floor(u.lo, 16);

    // Bound A1: Q <= Q_coupled
    i64 L_A1 = base_L + cub_lo - div_ceil(3 * (i128)max_Q_coupled_hi(box.a, box.b, box.c), 8);

    // Bound A2: Q <= 2*u/3 -> u/16 - (3/8)*(2u/3) = -(3/16)*u
    i64 L_A2 = rat_lo(3, 32) + div_floor(s.lo, 16) + div_floor(s2_lo, 32) + cub_lo
             - div_ceil(3 * (i128)u.hi, 16);

    // Bound A3: Q <= s^2/3 -> s/16 + s^2/32 - s^2/8 = s/16 - (3/32)*s^2 (concave in s)
    auto fs3 = [](i64 sv) { return div_floor(sv, 16) - div_ceil(3 * (i128)mul_hi(sv, sv), 32); };
    i64 L_A3 = rat_lo(3, 32) + std::min(fs3(s.lo), fs3(s.hi)) + div_floor(u.lo, 16) + cub_lo;

    // Bound B: qrow + coupled (C1, C2, C3) ladder penalty
    i64 qrow_hi = q_star_iv_hi(box.a.lo, box.a.hi)
                + q_star_iv_hi(box.b.lo, box.b.hi)
                + q_star_iv_hi(box.c.lo, box.c.hi);
    i64 discC_hi = std::max<i64>(0, 6 * u.hi - 2 * s2_lo);
    i64 Cmax_hi = std::min<i64>(SCALE, div_ceil((i128)s.hi + sqrt_hi(discC_hi), 3));
    i64 pen_B = 0;
    if (!col_penalty_hi(s, u, cub_lo, Cmax_hi, pen_B)) return BoxStatus::INFEASIBLE;
    i64 L_B = base_L - div_ceil(3 * (i128)qrow_hi, 8) - pen_B;

    // Bound B2: qrow + u/3 -> u/16 - (3/8)*(u/3) = -u/16
    i64 L_B2 = rat_lo(3, 32) + div_floor(s.lo, 16) + div_floor(s2_lo, 32) + cub_lo
             - div_ceil(3 * (i128)qrow_hi, 8) - div_ceil(u.hi, 16);

    i64 L_lo = std::max({L_A1, L_A2, L_A3, L_B, L_B2});
    if (L_lo <= 0) {
        gap_lo_out = -SCALE;
        return BoxStatus::UNCERTAIN;
    }
    i64 lhs_lo = 32 * mul_lo(L_lo, L_lo);
    i64 rhs_hi = 3 * pZ_hi;
    gap_lo_out = lhs_lo - rhs_hi;
    return (gap_lo_out > 0) ? BoxStatus::CERTIFIED : BoxStatus::UNCERTAIN;
}

static inline void split_box(const Box4& B, Box4& B1, Box4& B2) {
    i64 wa = B.a.hi - B.a.lo, wb = B.b.hi - B.b.lo, wc = B.c.hi - B.c.lo, wK = B.K.hi - B.K.lo;
    int dim = 0; i64 bw = wa;
    if (wb > bw) { bw = wb; dim = 1; }
    if (wc > bw) { bw = wc; dim = 2; }
    if (wK > bw) { bw = wK; dim = 3; }
    // Strict guarantee that lo < mid < hi so [lo, mid] U [mid, hi] = [lo, hi] with strict shrinkage!
    assert(bw >= 2);
    B1 = B;
    B2 = B;
    if (dim == 0) { i64 m = B.a.lo + wa / 2; B1.a.hi = m; B2.a.lo = m; }
    else if (dim == 1) { i64 m = B.b.lo + wb / 2; B1.b.hi = m; B2.b.lo = m; }
    else if (dim == 2) { i64 m = B.c.lo + wc / 2; B1.c.hi = m; B2.c.lo = m; }
    else { i64 m = B.K.lo + wK / 2; B1.K.hi = m; B2.K.lo = m; }
}

// Optional point-query mode (--check-point a b c K in Q30) for external cross-checking!
static int check_point_mode(i64 a, i64 b, i64 c, i64 K) {
    Box4 B = {{a, a}, {b, b}, {c, c}, {K, K}};
    if (!tighten4(B)) {
        std::cout << "INFEASIBLE\n";
        return 0;
    }
    i64 g = 0;
    BoxStatus st = certify_box(B, g);
    if (st == BoxStatus::INFEASIBLE) std::cout << "INFEASIBLE\n";
    else if (st == BoxStatus::CERTIFIED) std::cout << "CERTIFIED " << g << "\n";
    else std::cout << "UNCERTAIN " << g << "\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 6 && std::string(argv[1]) == "--check-point") {
        return check_point_mode(std::stoll(argv[2]), std::stoll(argv[3]),
                                std::stoll(argv[4]), std::stoll(argv[5]));
    }

    auto t0 = std::chrono::steady_clock::now();
    Box4 root = {{0, SCALE}, {0, SCALE}, {0, SCALE}, {0, 3 * SCALE}};
    assert(tighten4(root));

    // Seed parallel frontier deterministically
    std::vector<std::pair<Box4, int>> frontier = {{root, 0}};
    long long init_vis = 0, init_cert = 0, init_inf_cert = 0, init_inf_tight = 0, init_splits = 0;
    i64 init_min_gap = INT64_MAX;
    for (int d = 0; d < 12; ++d) {
        std::vector<std::pair<Box4, int>> next;
        for (const auto& [B, dep] : frontier) {
            init_vis++;
            i64 g = 0;
            BoxStatus st = certify_box(B, g);
            if (st == BoxStatus::CERTIFIED) { init_cert++; init_min_gap = std::min(init_min_gap, g); continue; }
            if (st == BoxStatus::INFEASIBLE) { init_inf_cert++; continue; }
            init_splits++;
            Box4 B1, B2;
            split_box(B, B1, B2);
            if (tighten4(B1)) next.push_back({B1, dep + 1}); else init_inf_tight++;
            if (tighten4(B2)) next.push_back({B2, dep + 1}); else init_inf_tight++;
        }
        frontier.swap(next);
        if (frontier.size() >= 1024 || frontier.empty()) break;
    }

    std::atomic<size_t> next_idx{0};
    std::atomic<long long> tot_vis{init_vis}, tot_cert{init_cert};
    std::atomic<long long> tot_inf_cert{init_inf_cert}, tot_inf_tight{init_inf_tight}, tot_splits{init_splits};
    std::atomic<int> max_dep{0};
    std::atomic<i64> min_gap{init_min_gap};

    auto worker = [&]() {
        long long vis = 0, cert = 0, inf_c = 0, inf_t = 0, spl = 0;
        int md = 0;
        i64 lmg = INT64_MAX;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= frontier.size()) break;
            std::vector<std::pair<Box4, int>> stk;
            stk.push_back(frontier[idx]);
            while (!stk.empty()) {
                auto [B, dep] = stk.back();
                stk.pop_back();
                vis++;
                if (dep > md) md = dep;
                i64 g = 0;
                BoxStatus st = certify_box(B, g);
                if (st == BoxStatus::CERTIFIED) {
                    cert++;
                    if (g < lmg) lmg = g;
                    continue;
                }
                if (st == BoxStatus::INFEASIBLE) {
                    inf_c++;
                    continue;
                }
                spl++;
                Box4 B1, B2;
                split_box(B, B1, B2);
                if (tighten4(B2)) stk.push_back({B2, dep + 1}); else inf_t++;
                if (tighten4(B1)) stk.push_back({B1, dep + 1}); else inf_t++;
            }
        }
        tot_vis += vis;
        tot_cert += cert;
        tot_inf_cert += inf_c;
        tot_inf_tight += inf_t;
        tot_splits += spl;
        int old_d = max_dep.load();
        while (md > old_d && !max_dep.compare_exchange_weak(old_d, md)) {}
        i64 old_g = min_gap.load();
        while (lmg < old_g && !min_gap.compare_exchange_weak(old_g, lmg)) {}
    };

    const unsigned n_threads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::vector<std::thread> ths;
    for (unsigned t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto& t : ths) t.join();

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long long vis_n = tot_vis.load();
    long long cert_n = tot_cert.load();
    long long inf_c_n = tot_inf_cert.load();
    long long inf_t_n = tot_inf_tight.load();
    long long spl_n = tot_splits.load();
    // Exact binary-tree node conservation: every split creates 2 children; no box dropped!
    assert(vis_n == cert_n + inf_c_n + spl_n);
    assert(vis_n + inf_t_n == 1 + 2 * spl_n);
    assert(min_gap.load() > 0);

    std::cout << "===================================================================\n";
    std::cout << "  100% EXACT INTEGER (__int128 Q30) 4D CERTIFICATION COMPLETE      \n";
    std::cout << "  ZERO FLOATING-POINT ARITHMETIC IN CERTIFICATION                  \n";
    std::cout << "===================================================================\n";
    std::cout << "  Domain:       1 >= a >= b >= c >= 0, a+b+c >= 9/20, K feasible\n";
    std::cout << "  Scale:        2^30 = " << SCALE << " (S0_LO = " << S0_LO << " <= 9/20 * 2^30)\n";
    std::cout << "  Threads:      " << n_threads << "\n";
    std::cout << "  Time:         " << std::fixed << std::setprecision(3) << dt << " s\n";
    std::cout << "  Visited:      " << vis_n << " (splits=" << spl_n << ")\n";
    std::cout << "  Certified:    " << cert_n << " leaf boxes\n";
    std::cout << "  Infeasible:   " << (inf_c_n + inf_t_n)
              << " (tighten=" << inf_t_n << ", certify=" << inf_c_n << ")\n";
    std::cout << "  Tree check:   EXACT (" << vis_n << " + " << inf_t_n
              << " == 1 + 2 * " << spl_n << ")\n";
    std::cout << "  Max depth:    " << max_dep.load() << "\n";
    std::cout << "  Min gap_lo:   " << min_gap.load() << " / 2^30  (> 0 strictly!)\n";
    return 0;
}
