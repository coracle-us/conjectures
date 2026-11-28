#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <algorithm>
#include <memory>
#include <chrono>
#include <cstdint>
#include <cassert>
#include <iomanip>
#include <string>

// ============================================================================
// EXACT Q20 (__int128) TREE GENERATOR & INDEPENDENT CHECKER FOR LEAN 4
// Emits 4 balanced Lean 4 tree shard files (Order4Tree1..4.lean) plus top split
// parameters, using 100% exact integer arithmetic with precomputed sqrt witnesses!
// Every emitted leaf is ALSO verified by an independent clean Lean-mirror checker
// with exact integer assertions before writing any .lean file!
// ============================================================================

using i64 = int64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int SHIFT = 20;
static constexpr i64 SCALE = (1LL << SHIFT); // 1048576
static constexpr i64 S0_LO = SCALE / 4;      // 262144 (= exact 1/4)
static constexpr i64 HALF  = SCALE / 2;      // 524288 (= exact 1/2)
static constexpr i64 E38   = 3 * SCALE / 8;  // 393216 (= exact 3/8)

// Exact floor(n / d) for d > 0 (matches Lean Int.ediv n d for d > 0!)
static inline i64 div_floor(i128 n, i128 d) {
    assert(d > 0);
    i128 q = n / d;
    if (n % d < 0) q -= 1;
    assert(q * d <= n && n < (q + 1) * d);
    return (i64)q;
}

// Exact ceil(n / d) for d > 0 (matches Lean Int.ediv (n + d - 1) d for d > 0!)
static inline i64 div_ceil(i128 n, i128 d) {
    assert(d > 0);
    i64 q = div_floor(n + d - 1, d);
    assert((q - 1) * d < n && n <= q * d);
    return q;
}

static inline i64 rat_lo(i64 p, i64 q) { return div_floor((i128)p * SCALE, q); }
static inline i64 rat_hi(i64 p, i64 q) { return div_ceil((i128)p * SCALE, q); }
static inline i64 mul_lo(i64 a, i64 b) { return div_floor((i128)a * b, SCALE); }
static inline i64 mul_hi(i64 a, i64 b) { return div_ceil((i128)a * b, SCALE); }

static inline u128 isqrt128(u128 n) {
    if (n == 0) return 0;
    int bits = 0; u128 t = n; while (t) { t >>= 1; bits++; }
    u128 x = (u128)1 << ((bits + 1) / 2);
    while (true) { u128 y = (x + n / x) >> 1; if (y >= x) break; x = y; }
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    assert(x * x <= n && (x + 1) * (x + 1) > n);
    return x;
}
static inline i64 sqrt_lo(i64 a) { return a <= 0 ? 0 : (i64)isqrt128((u128)a * SCALE); }
static inline i64 sqrt_hi(i64 a) {
    if (a <= 0) return 0;
    u128 t = (u128)a * SCALE; u128 r = isqrt128(t);
    if (r * r < t) r++;
    assert(r * r >= t);
    return (i64)r;
}

struct Box4 { i64 aLo, aHi, bLo, bHi, cLo, cHi, kLo, kHi; };

static inline i64 q2_pt_hi(i64 R) {
    if (R <= 0 || R >= SCALE) return 0;
    if (3 * (i128)R <= SCALE) return div_ceil((i128)R * R, 3 * (i128)SCALE);
    if (8 * (i128)R <= 3 * (i128)SCALE) return div_ceil(57 * (i128)R + 13 * (i128)SCALE, 864);
    if (2 * (i128)R <= SCALE) return div_ceil(314 * (i128)R - 49 * (i128)SCALE, 1728);
    i64 d = SCALE - R; return div_ceil((i128)d * d, 4 * (i128)SCALE);
}

static inline i64 q2_iv_hi(i64 l, i64 h) {
    l = std::max<i64>(0, l); h = std::min<i64>(SCALE, h);
    if (l > h) return 0;
    if (h <= HALF) return q2_pt_hi(h);
    if (l >= HALF) return q2_pt_hi(l);
    return SCALE / 16; // 65536
}

static inline i64 psi0_lo(i64 R) {
    if (R <= 0) return 0;
    if (3 * (i128)R <= SCALE) return div_floor((i128)R * R, 32 * (i128)SCALE);
    return div_floor(5 * (i128)mul_lo(R, R), 32) - div_ceil(3 * (i128)q2_pt_hi(R), 8);
}

static inline i64 psi1_pt_lo(i64 R) {
    return -div_ceil(mul_hi(R, R), 16) - div_ceil(3 * (i128)q2_pt_hi(R), 8);
}
static inline i64 psi1_iv_lo(i64 lo, i64 hi) {
    i64 res = std::min(psi1_pt_lo(lo), psi1_pt_lo(hi));
    if (lo <= HALF && HALF <= hi) res = std::min(res, rat_lo(-5, 128));
    return res;
}

static inline i64 psi3_pt_lo(i64 R) {
    if (R <= 0) return 0;
    if (3 * (i128)R <= SCALE) return -div_ceil((i128)R * R, 16 * (i128)SCALE);
    return div_floor(mul_lo(R, R), 16) - div_ceil(3 * (i128)q2_pt_hi(R), 8);
}
static inline i64 psi3_iv_lo(i64 lo, i64 hi) {
    i64 res = std::min(psi3_pt_lo(lo), psi3_pt_lo(hi));
    i64 t3l = rat_lo(1, 3), t3h = rat_hi(1, 3);
    if (lo <= t3h && t3l <= hi) res = std::min(res, rat_lo(-1, 144));
    if (lo <= HALF && HALF <= hi) res = std::min(res, rat_lo(-1, 128));
    return res;
}

static inline i64 u_max_pt_hi(i64 s) {
    if (s <= SCALE) return mul_hi(s, s);
    if (s <= 2 * SCALE) { i64 d = s - SCALE; return SCALE + mul_hi(d, d); }
    i64 d = s - 2 * SCALE; return 2 * SCALE + mul_hi(d, d);
}

static inline i64 phi1_range_hi(i64 slo, i64 shi, i64 Cmax) {
    if (Cmax < 0 || 3 * (i128)Cmax < slo) return -1;
    struct BP { i64 lo, hi, qhi; };
    BP bps[4]; int np = 0;
    bps[np++] = {0, 0, 0};
    i64 t3l = rat_lo(1, 3), t3h = rat_hi(1, 3);
    if (t3l <= Cmax) bps[np++] = {t3l, std::min(Cmax, t3h), rat_hi(1, 27)};
    if (HALF <= Cmax) bps[np++] = {HALF, HALF, SCALE / 16};
    if (Cmax > 0) bps[np++] = {Cmax, Cmax, q2_pt_hi(Cmax)};
    i64 best = -1;
    for (int i = 0; i < np; ++i) for (int j = i; j < np; ++j) {
        i64 il = std::max<i64>(0, slo - bps[i].hi - bps[j].hi);
        i64 ih = std::min(Cmax, shi - bps[i].lo - bps[j].lo);
        if (il <= ih) best = std::max(best, bps[i].qhi + bps[j].qhi + q2_iv_hi(il, ih));
    }
    return best;
}

// EXACT mirror of Lean `tighten1`:
static inline Box4 tighten1_box(const Box4& B) {
    i64 aLo0 = std::max<i64>(0, B.aLo), aHi0 = std::min<i64>(SCALE, B.aHi);
    i64 bLo0 = std::max<i64>(0, B.bLo), bHi0 = std::min<i64>(SCALE, B.bHi);
    i64 cLo0 = std::max<i64>(0, B.cLo), cHi0 = std::min<i64>(SCALE, B.cHi);
    i64 kLo0 = std::max<i64>(0, B.kLo);
    i64 aLo1 = std::max(aLo0, bLo0);
    i64 bHi1 = std::min(bHi0, aHi0);
    i64 bLo1 = std::max(bLo0, cLo0);
    i64 cHi1 = std::min(cHi0, bHi1);
    i64 aLo2 = std::max(aLo1, bLo1);
    i64 cHi2 = std::min(cHi1, bHi1);
    i64 aLo3 = std::max(aLo2, S0_LO - bHi1 - cHi2);
    i64 bLo3 = std::max(bLo1, S0_LO - aHi0 - cHi2);
    i64 cLo3 = std::max(cLo0, S0_LO - aHi0 - bHi1);
    if (aLo3 > aHi0 || bLo3 > bHi1 || cLo3 > cHi2) {
        return {aLo3, aHi0, bLo3, bHi1, cLo3, cHi2, kLo0, B.kHi};
    }
    i64 Ud = std::min(mul_hi(aHi0, bHi1), mul_hi(SCALE - aLo3, SCALE - bLo3));
    i64 Ue = std::min(mul_hi(aHi0, cHi2), mul_hi(SCALE - aLo3, SCALE - cLo3));
    i64 Uf = std::min(mul_hi(bHi1, cHi2), mul_hi(SCALE - bLo3, SCALE - cLo3));
    i64 Dlo = mul_lo(aLo3, aLo3) + mul_lo(bLo3, bLo3) + mul_lo(cLo3, cLo3);
    i64 e2Hi = mul_hi(aHi0, bHi1) + mul_hi(aHi0, cHi2) + mul_hi(bHi1, cHi2);
    i64 kmaxUm = u_max_pt_hi(aHi0 + bHi1 + cHi2) - Dlo;
    i64 kHi3 = std::min({B.kHi, 2 * (Ud + Ue + Uf), kmaxUm, 2 * e2Hi});
    return {aLo3, aHi0, bLo3, bHi1, cLo3, cHi2, kLo0, kHi3};
}

static inline bool is_empty_box(const Box4& B) {
    return B.aLo > B.aHi || B.bLo > B.bHi || B.cLo > B.cHi || B.kLo > B.kHi;
}

// 6 permutations of (0=d, 1=e, 2=f) for Toff weights
static constexpr int PERMS6[6][3] = {
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
};

struct LeafCert {
    int kind; // 0=uncertain, 1=pruneEmpty, 2=pruneU, 3=pruneDet2a, 4=pruneDet2b, 5=prunePhi1, 6=leaf
    int lMode;    // 0=L0, 1=L1, 2=L3
    int detMode;  // 0=abc, 1=det2a, 2=det2b, 3=det3
    bool kLin;
    int toffPerm; // 0..5
    i64 dlWit;
    i64 rcWit;
    i64 gap;
};

static inline i64 max_spread_hi(const Box4& B) {
    i64 best = 0;
    for (i64 av : {B.aLo, B.aHi})
        for (i64 bv : {B.bLo, B.bHi})
            for (i64 cv : {B.cLo, B.cHi}) {
                i64 x1 = av - bv, x2 = av - cv, x3 = bv - cv;
                i64 sp = mul_hi(x1, x1) + mul_hi(x2, x2) + mul_hi(x3, x3);
                if (sp > best) best = sp;
            }
    return best;
}

static LeafCert try_certify(const Box4& B) {
    LeafCert res{};
    if (is_empty_box(B)) { res.kind = 1; return res; }
    i64 sLo = B.aLo + B.bLo + B.cLo, sHi = B.aHi + B.bHi + B.cHi;
    i64 Dlo = mul_lo(B.aLo, B.aLo) + mul_lo(B.bLo, B.bLo) + mul_lo(B.cLo, B.cLo);
    i64 Dhi = mul_hi(B.aHi, B.aHi) + mul_hi(B.bHi, B.bHi) + mul_hi(B.cHi, B.cHi);
    i64 umHi = u_max_pt_hi(sHi);
    i64 uLo = std::max(Dlo + B.kLo, div_floor((i128)sLo * sLo, 3 * (i128)SCALE));
    i64 uHi = std::min(Dhi + B.kHi, umHi);
    if (uLo > uHi) { res.kind = 2; return res; }

    i64 Ud = std::min(mul_hi(B.aHi, B.bHi), mul_hi(SCALE - B.aLo, SCALE - B.bLo));
    i64 Ue = std::min(mul_hi(B.aHi, B.cHi), mul_hi(SCALE - B.aLo, SCALE - B.cLo));
    i64 Uf = std::min(mul_hi(B.bHi, B.cHi), mul_hi(SCALE - B.bLo, SCALE - B.cLo));

    i64 s2l = mul_lo(sLo, sLo), s2h = mul_hi(sHi, sHi), u2h = mul_hi(uHi, uHi);
    i64 e2Lo = mul_lo(B.aLo, B.bLo) + mul_lo(B.aLo, B.cLo) + mul_lo(B.bLo, B.cLo);
    i64 smul = std::max<i64>({0, s2l - uHi, 2 * e2Lo - B.kHi});
    i64 polyHi = 3 * u2h - mul_lo(smul, smul);

    i64 abch = mul_hi(mul_hi(B.aHi, B.bHi), B.cHi);
    i64 sm1 = std::max(std::abs(sLo - SCALE), std::abs(sHi - SCALE));
    i64 det2a = div_ceil((i128)mul_hi(sm1, sm1) + SCALE - uLo, 2);
    if (det2a < 0) { res.kind = 3; return res; }
    i64 det2b = mul_hi(mul_hi(SCALE - B.aLo, SCALE - B.bLo), SCALE - B.cLo) + abch - div_floor(B.kLo, 2);
    if (det2b < 0) { res.kind = 4; return res; }

    i64 dab = std::max<i64>(0, B.aLo - B.bHi);
    i64 dac = std::max<i64>(0, B.aLo - B.cHi);
    i64 dbc = std::max<i64>(0, B.bLo - B.cHi);
    i64 spreadLo = mul_lo(dab, dab) + mul_lo(dac, dac) + mul_lo(dbc, dbc) + 3 * B.kLo;
    i64 d2Lo = std::max<i64>({0, div_floor(3 * (i128)uLo - s2h, 2), div_floor(spreadLo, 2)});
    i64 dl = sqrt_lo(d2Lo);
    i64 det3 = (dl >= sHi) ? 0 : div_ceil((i128)mul_hi(sHi - dl, sHi - dl) * (sHi + 2 * dl), 27 * (i128)SCALE);

    i64 dets[4] = {abch, det2a, det2b, det3};
    int detMode = 0;
    for (int i = 1; i < 4; ++i) if (dets[i] < dets[detMode]) detMode = i;
    i64 detHi = dets[detMode];

    // Toff weights & permutation
    i64 W[3] = {
        div_ceil(B.cHi, 2) - div_floor(3 * ((i128)B.aLo * B.aLo + (i128)B.bLo * B.bLo), 4 * (i128)SCALE),
        div_ceil(B.bHi, 2) - div_floor(3 * ((i128)B.aLo * B.aLo + (i128)B.cLo * B.cLo), 4 * (i128)SCALE),
        div_ceil(B.aHi, 2) - div_floor(3 * ((i128)B.bLo * B.bLo + (i128)B.cLo * B.cLo), 4 * (i128)SCALE)
    };
    i64 U[3] = {Ud, Ue, Uf};
    int permIdx = 0;
    for (int p = 0; p < 6; ++p) {
        if (W[PERMS6[p][0]] >= W[PERMS6[p][1]] && W[PERMS6[p][1]] >= W[PERMS6[p][2]]) {
            permIdx = p; break;
        }
    }
    i64 W1 = W[PERMS6[permIdx][0]], W2 = W[PERMS6[permIdx][1]], W3 = W[PERMS6[permIdx][2]];
    i64 U1 = U[PERMS6[permIdx][0]], U2 = U[PERMS6[permIdx][1]];
    i64 Slo = div_floor(B.kLo, 2), Shi = div_ceil(B.kHi, 2);
    i64 toffHi = mul_hi(W1 - W2, std::min(U1, Shi))
               + mul_hi(W2 - W3, std::min(U1 + U2, Shi))
               + mul_hi(W3, W3 >= 0 ? Shi : Slo);
    i64 SloPt = div_floor(B.kLo, 2), ShiPt = div_ceil(B.kLo, 2);
    i64 toffKlo = mul_hi(W1 - W2, std::min(U1, ShiPt))
                + mul_hi(W2 - W3, std::min(U1 + U2, ShiPt))
                + mul_hi(W3, W3 >= 0 ? ShiPt : SloPt);
    i64 slopeS = (Slo >= U1 + U2) ? W3 : (Slo >= U1 ? W2 : W1);
    i64 slopeK = div_ceil(slopeS, 2);

    i64 detTerm = div_ceil((i128)(SCALE + sHi) * detHi, 4 * (i128)SCALE);
    i64 pZHi = rat_hi(3, 32) + div_ceil(uHi, 16) + div_ceil(polyHi, 32) + detTerm + toffHi;

    i64 u0Hi = std::min(Dhi + B.kLo, umHi);
    i64 smul0 = std::max<i64>({0, s2l - u0Hi, 2 * e2Lo - B.kLo});
    i64 poly0Hi = 3 * mul_hi(u0Hi, u0Hi) - mul_lo(smul0, smul0);
    i64 polySlope = div_ceil(2 * (i128)(u0Hi + uHi) + 2 * (i128)s2h, 32);
    i64 pZKlo = rat_hi(3, 32) + div_ceil(u0Hi, 16) + div_ceil(poly0Hi, 32) + detTerm + toffKlo;
    i64 pZKslope = rat_hi(1, 16) + polySlope + slopeK;

    // Cmax for L3 & prunePhi1
    i64 discC = std::min(std::max<i64>(0, 6 * uHi - 2 * s2l), 2 * max_spread_hi(B) + 6 * B.kHi);
    i64 rc = sqrt_hi(discC);
    i64 Cmax = std::min<i64>(SCALE, div_ceil((i128)sHi + rc, 3));
    if (3 * (i128)Cmax < sLo) { res.kind = 5; res.rcWit = rc; return res; }
    i64 qcol0 = phi1_range_hi(sLo, sHi, Cmax);
    assert(qcol0 >= 0);

    // 3 bounds L0, L1, L3:
    auto f_s48 = [](i64 sv) { return div_floor(sv, 48) - div_ceil(mul_hi(sv, sv), 48); };
    i64 L0 = rat_lo(3, 32) + std::min(f_s48(sLo), f_s48(sHi))
           + psi0_lo(B.aLo) + psi0_lo(B.bLo) + psi0_lo(B.cLo)
           + div_floor(5 * (i128)B.kLo, 96);
    i64 L1 = rat_lo(3, 32) + div_floor(sLo, 48) + div_floor(7 * (i128)s2l, 96)
           + psi1_iv_lo(B.aLo, B.aHi) + psi1_iv_lo(B.bLo, B.bHi) + psi1_iv_lo(B.cLo, B.cHi)
           + div_floor(B.kLo, 48);
    i64 L3 = rat_lo(3, 32) + div_floor(sLo, 48) + div_floor(7 * (i128)s2l, 96)
           + psi3_iv_lo(B.aLo, B.aHi) + psi3_iv_lo(B.bLo, B.bHi) + psi3_iv_lo(B.cLo, B.cHi)
           + div_floor(7 * (i128)B.kLo, 48) - div_ceil(3 * (i128)qcol0, 8);

    i64 Ls[3] = {L0, L1, L3};
    i64 alphas[3] = {rat_lo(5, 96), rat_lo(1, 48), rat_lo(7, 48)};
    i64 wK = B.kHi - B.kLo;

    // Prefer L0/L1 over L3 if they already certify (faster in Lean kernel — no Phi1!),
    // otherwise maximize gap!
    i64 bestGap = INT64_MIN / 4;
    int bestL = 0; bool bestKlin = false;
    bool foundCert = false;
    for (int i = 0; i < 3; ++i) {
        if (Ls[i] <= 0) {
            if (!foundCert && (-SCALE + Ls[i]) > bestGap) { bestGap = -SCALE + Ls[i]; bestL = i; bestKlin = false; }
            continue;
        }
        i64 gPlain = 32 * mul_lo(Ls[i], Ls[i]) - 3 * pZHi;
        i64 baseG = 32 * mul_lo(Ls[i], Ls[i]) - 3 * pZKlo;
        i64 slopeG = 64 * mul_lo(Ls[i], alphas[i]) - 3 * pZKslope;
        i64 gLin = (slopeG >= 0) ? baseG : (baseG + mul_lo(slopeG, wK));
        // If L0 or L1 already certifies, take it immediately!
        if (i < 2 && (gPlain > 0 || gLin > 0)) {
            res.kind = 6; res.lMode = i; res.detMode = detMode;
            res.kLin = !(gPlain > 0); res.toffPerm = permIdx;
            res.dlWit = (detMode == 3) ? dl : 0; res.rcWit = 0;
            res.gap = (gPlain > 0) ? gPlain : gLin;
            return res;
        }
        i64 gMax = std::max(gPlain, gLin);
        bool kl = (gLin > gPlain);
        if (gMax > 0) foundCert = true;
        if (gMax > bestGap) { bestGap = gMax; bestL = i; bestKlin = kl; }
    }
    res.gap = bestGap;
    if (bestGap > 0) {
        res.kind = 6; res.lMode = bestL; res.detMode = detMode;
        res.kLin = bestKlin; res.toffPerm = permIdx;
        res.dlWit = (detMode == 3) ? dl : 0;
        res.rcWit = (bestL == 2) ? rc : 0;
    } else {
        res.kind = 0;
    }
    return res;
}

struct Node {
    bool isSplit;
    int dim;
    i64 mid;
    std::unique_ptr<Node> left, right;
    LeafCert leaf;
    int leaves;
};

static std::unique_ptr<Node> build_tree(const Box4& B_in) {
    Box4 B = tighten1_box(B_in);
    LeafCert lc = try_certify(B);
    auto n = std::make_unique<Node>();
    if (lc.kind != 0) {
        n->isSplit = false; n->leaf = lc; n->leaves = 1;
        return n;
    }
    i64 w[4] = {B.aHi - B.aLo, B.bHi - B.bLo, B.cHi - B.cLo, B.kHi - B.kLo};
    i64 maxw = std::max({w[0], w[1], w[2], w[3]});
    i64 t3 = rat_lo(1, 3);
    int best_d = -1; i64 best_m = 0; i64 best_score = INT64_MIN;
    for (int d = 0; d < 4; ++d) {
        if (w[d] < 2 || w[d] * 5 < maxw) continue;
        i64 lo = (d==0?B.aLo:(d==1?B.bLo:(d==2?B.cLo:B.kLo)));
        i64 hi = (d==0?B.aHi:(d==1?B.bHi:(d==2?B.cHi:B.kHi)));
        std::vector<i64> cands = { lo + (hi - lo) / 2 };
        if (hi - lo >= 8) {
            cands.push_back(lo + (hi - lo) / 3);
            cands.push_back(lo + (hi - lo) * 2 / 3);
            if (hi - lo >= 16) {
                cands.push_back(lo + (hi - lo) / 4);
                cands.push_back(lo + (hi - lo) * 3 / 4);
            }
            if (d < 3) {
                for (i64 bp : {t3, E38, HALF})
                    if (lo + (hi-lo)/8 < bp && bp < hi - (hi-lo)/8) cands.push_back(bp);
            }
        }
        for (i64 mid : cands) {
            if (mid <= lo || mid >= hi) continue;
            Box4 c1 = B, c2 = B;
            if (d == 0) { c1.aHi = mid; c2.aLo = mid; }
            else if (d == 1) { c1.bHi = mid; c2.bLo = mid; }
            else if (d == 2) { c1.cHi = mid; c2.cLo = mid; }
            else { c1.kHi = mid; c2.kLo = mid; }
            LeafCert lc1 = try_certify(tighten1_box(c1));
            LeafCert lc2 = try_certify(tighten1_box(c2));
            i64 g1 = (lc1.kind != 0) ? SCALE * 2 : lc1.gap;
            i64 g2 = (lc2.kind != 0) ? SCALE * 2 : lc2.gap;
            i64 score = std::min(g1, g2) + (g1 + g2) / 4;
            if (lc1.kind != 0 && lc2.kind != 0) score += SCALE * 8;
            if (score > best_score) { best_score = score; best_d = d; best_m = mid; }
        }
    }
    assert(best_d >= 0);
    Box4 B1 = B, B2 = B;
    if (best_d == 0) { B1.aHi = best_m; B2.aLo = best_m; }
    else if (best_d == 1) { B1.bHi = best_m; B2.bLo = best_m; }
    else if (best_d == 2) { B1.cHi = best_m; B2.cLo = best_m; }
    else { B1.kHi = best_m; B2.kLo = best_m; }
    n->isSplit = true; n->dim = best_d; n->mid = best_m;
    n->left = build_tree(B1);
    n->right = build_tree(B2);
    n->leaves = n->left->leaves + n->right->leaves;
    return n;
}

// Independent verification mirroring EXACTLY what Lean's `checkTree` will check!
static bool verify_tree(const Node* n, const Box4& B_in) {
    Box4 B = tighten1_box(B_in);
    if (n->isSplit) {
        Box4 B1 = B, B2 = B;
        if (n->dim == 0) { B1.aHi = n->mid; B2.aLo = n->mid; }
        else if (n->dim == 1) { B1.bHi = n->mid; B2.bLo = n->mid; }
        else if (n->dim == 2) { B1.cHi = n->mid; B2.cLo = n->mid; }
        else { B1.kHi = n->mid; B2.kLo = n->mid; }
        return verify_tree(n->left.get(), B1) && verify_tree(n->right.get(), B2);
    }
    const LeafCert& lc = n->leaf;
    if (lc.kind == 1) return is_empty_box(B);
    if (is_empty_box(B)) return false;
    if (B.aLo < 0 || B.aHi > SCALE || B.bLo < 0 || B.bHi > SCALE || B.cLo < 0 || B.cHi > SCALE || B.kLo < 0)
        return false;
    i64 sLo = B.aLo + B.bLo + B.cLo, sHi = B.aHi + B.bHi + B.cHi;
    i64 Dlo = mul_lo(B.aLo, B.aLo) + mul_lo(B.bLo, B.bLo) + mul_lo(B.cLo, B.cLo);
    i64 Dhi = mul_hi(B.aHi, B.aHi) + mul_hi(B.bHi, B.bHi) + mul_hi(B.cHi, B.cHi);
    i64 umHi = u_max_pt_hi(sHi);
    i64 uLo = std::max(Dlo + B.kLo, div_floor((i128)sLo * sLo, 3 * (i128)SCALE));
    i64 uHi = std::min(Dhi + B.kHi, umHi);
    if (lc.kind == 2) return uLo > uHi;
    if (uLo > uHi) return false;
    i64 abch = mul_hi(mul_hi(B.aHi, B.bHi), B.cHi);
    i64 sm1 = std::max(std::abs(sLo - SCALE), std::abs(sHi - SCALE));
    i64 det2a = div_ceil((i128)mul_hi(sm1, sm1) + SCALE - uLo, 2);
    if (lc.kind == 3) return det2a < 0;
    i64 det2b = mul_hi(mul_hi(SCALE - B.aLo, SCALE - B.bLo), SCALE - B.cLo) + abch - div_floor(B.kLo, 2);
    if (lc.kind == 4) return det2b < 0;
    i64 s2l = mul_lo(sLo, sLo), s2h = mul_hi(sHi, sHi);
    if (lc.kind == 5) {
        i64 discC = std::min(std::max<i64>(0, 6 * uHi - 2 * s2l), 2 * max_spread_hi(B) + 6 * B.kHi);
        if (lc.rcWit < 0 || (i128)lc.rcWit * lc.rcWit < (i128)discC * SCALE) return false;
        i64 Cmax = std::min<i64>(SCALE, div_ceil((i128)sHi + lc.rcWit, 3));
        return 3 * (i128)Cmax < sLo;
    }
    assert(lc.kind == 6);
    // Check detHi
    i64 detHi = 0;
    if (lc.detMode == 0) detHi = abch;
    else if (lc.detMode == 1) detHi = det2a;
    else if (lc.detMode == 2) detHi = det2b;
    else {
        i64 dab = std::max<i64>(0, B.aLo - B.bHi);
        i64 dac = std::max<i64>(0, B.aLo - B.cHi);
        i64 dbc = std::max<i64>(0, B.bLo - B.cHi);
        i64 spreadLo = mul_lo(dab, dab) + mul_lo(dac, dac) + mul_lo(dbc, dbc) + 3 * B.kLo;
        i64 d2Lo = std::max<i64>({0, div_floor(3 * (i128)uLo - s2h, 2), div_floor(spreadLo, 2)});
        if (lc.dlWit < 0 || (i128)lc.dlWit * lc.dlWit > (i128)d2Lo * SCALE) return false;
        detHi = (lc.dlWit >= sHi) ? 0
              : div_ceil((i128)mul_hi(sHi - lc.dlWit, sHi - lc.dlWit) * (sHi + 2 * lc.dlWit), 27 * (i128)SCALE);
    }
    i64 Ud = std::min(mul_hi(B.aHi, B.bHi), mul_hi(SCALE - B.aLo, SCALE - B.bLo));
    i64 Ue = std::min(mul_hi(B.aHi, B.cHi), mul_hi(SCALE - B.aLo, SCALE - B.cLo));
    i64 Uf = std::min(mul_hi(B.bHi, B.cHi), mul_hi(SCALE - B.bLo, SCALE - B.cLo));
    i64 W[3] = {
        div_ceil(B.cHi, 2) - div_floor(3 * ((i128)B.aLo * B.aLo + (i128)B.bLo * B.bLo), 4 * (i128)SCALE),
        div_ceil(B.bHi, 2) - div_floor(3 * ((i128)B.aLo * B.aLo + (i128)B.cLo * B.cLo), 4 * (i128)SCALE),
        div_ceil(B.aHi, 2) - div_floor(3 * ((i128)B.bLo * B.bLo + (i128)B.cLo * B.cLo), 4 * (i128)SCALE)
    };
    i64 U[3] = {Ud, Ue, Uf};
    i64 W1 = W[PERMS6[lc.toffPerm][0]], W2 = W[PERMS6[lc.toffPerm][1]], W3 = W[PERMS6[lc.toffPerm][2]];
    i64 U1 = U[PERMS6[lc.toffPerm][0]], U2 = U[PERMS6[lc.toffPerm][1]];
    if (!(W1 >= W2 && W2 >= W3)) return false;

    i64 L = 0, alpha = 0;
    if (lc.lMode == 0) {
        auto f_s48 = [](i64 sv) { return div_floor(sv, 48) - div_ceil(mul_hi(sv, sv), 48); };
        L = rat_lo(3, 32) + std::min(f_s48(sLo), f_s48(sHi))
          + psi0_lo(B.aLo) + psi0_lo(B.bLo) + psi0_lo(B.cLo) + div_floor(5 * (i128)B.kLo, 96);
        alpha = rat_lo(5, 96);
    } else if (lc.lMode == 1) {
        L = rat_lo(3, 32) + div_floor(sLo, 48) + div_floor(7 * (i128)s2l, 96)
          + psi1_iv_lo(B.aLo, B.aHi) + psi1_iv_lo(B.bLo, B.bHi) + psi1_iv_lo(B.cLo, B.cHi)
          + div_floor(B.kLo, 48);
        alpha = rat_lo(1, 48);
    } else {
        i64 discC = std::min(std::max<i64>(0, 6 * uHi - 2 * s2l), 2 * max_spread_hi(B) + 6 * B.kHi);
        if (lc.rcWit < 0 || (i128)lc.rcWit * lc.rcWit < (i128)discC * SCALE) return false;
        i64 Cmax = std::min<i64>(SCALE, div_ceil((i128)sHi + lc.rcWit, 3));
        i64 qcol0 = phi1_range_hi(sLo, sHi, Cmax);
        if (qcol0 < 0) return false;
        L = rat_lo(3, 32) + div_floor(sLo, 48) + div_floor(7 * (i128)s2l, 96)
          + psi3_iv_lo(B.aLo, B.aHi) + psi3_iv_lo(B.bLo, B.bHi) + psi3_iv_lo(B.cLo, B.cHi)
          + div_floor(7 * (i128)B.kLo, 48) - div_ceil(3 * (i128)qcol0, 8);
        alpha = rat_lo(7, 48);
    }
    if (L <= 0) return false;
    i64 detTerm = div_ceil((i128)(SCALE + sHi) * detHi, 4 * (i128)SCALE);
    i64 e2Lo = mul_lo(B.aLo, B.bLo) + mul_lo(B.aLo, B.cLo) + mul_lo(B.bLo, B.cLo);
    if (!lc.kLin) {
        i64 smul = std::max<i64>({0, s2l - uHi, 2 * e2Lo - B.kHi});
        i64 polyHi = 3 * mul_hi(uHi, uHi) - mul_lo(smul, smul);
        i64 Slo = div_floor(B.kLo, 2), Shi = div_ceil(B.kHi, 2);
        i64 toffHi = mul_hi(W1 - W2, std::min(U1, Shi))
                   + mul_hi(W2 - W3, std::min(U1 + U2, Shi))
                   + mul_hi(W3, W3 >= 0 ? Shi : Slo);
        i64 pZHi = rat_hi(3, 32) + div_ceil(uHi, 16) + div_ceil(polyHi, 32) + detTerm + toffHi;
        return 32 * mul_lo(L, L) > 3 * pZHi;
    } else {
        i64 u0Hi = std::min(Dhi + B.kLo, umHi);
        i64 smul0 = std::max<i64>({0, s2l - u0Hi, 2 * e2Lo - B.kLo});
        i64 poly0Hi = 3 * mul_hi(u0Hi, u0Hi) - mul_lo(smul0, smul0);
        i64 polySlope = div_ceil(2 * (i128)(u0Hi + uHi) + 2 * (i128)s2h, 32);
        i64 SloPt = div_floor(B.kLo, 2), ShiPt = div_ceil(B.kLo, 2);
        i64 toffKlo = mul_hi(W1 - W2, std::min(U1, ShiPt))
                    + mul_hi(W2 - W3, std::min(U1 + U2, ShiPt))
                    + mul_hi(W3, W3 >= 0 ? ShiPt : SloPt);
        i64 slopeS = (SloPt >= U1 + U2) ? W3 : (SloPt >= U1 ? W2 : W1);
        i64 pZKlo = rat_hi(3, 32) + div_ceil(u0Hi, 16) + div_ceil(poly0Hi, 32) + detTerm + toffKlo;
        i64 pZKslope = rat_hi(1, 16) + polySlope + div_ceil(slopeS, 2);
        i64 baseG = 32 * mul_lo(L, L) - 3 * pZKlo;
        i64 slopeG = 64 * mul_lo(L, alpha) - 3 * pZKslope;
        i64 g = (slopeG >= 0) ? baseG : (baseG + mul_lo(slopeG, B.kHi - B.kLo));
        return g > 0;
    }
}

// Emit compact Lean 4 expression for a CertTree (using short helper constructors to keep file tiny!)
static void emit_node(std::ostream& os, const Node* n) {
    if (!n->isSplit) {
        const LeafCert& lc = n->leaf;
        if (lc.kind == 1) os << "E";
        else if (lc.kind == 2) os << "U";
        else if (lc.kind == 3) os << "D0";
        else if (lc.kind == 4) os << "D1";
        else if (lc.kind == 5) os << "(P " << lc.rcWit << ")";
        else {
            os << "(L " << lc.lMode << " " << lc.detMode << " "
               << (lc.kLin ? "true" : "false") << " " << lc.toffPerm
               << " " << lc.dlWit << " " << lc.rcWit << ")";
        }
        return;
    }
    os << "(S " << n->dim << " " << n->mid << " ";
    emit_node(os, n->left.get());
    os << " ";
    emit_node(os, n->right.get());
    os << ")";
}

// Even better: emit flat-let balanced chunks or direct tree (depth <= 36 -> recursion depth <= 36 is tiny!)
// Wait: let's also split the tree into N balanced subtrees (say 8 shards of ~600 leaves each) by splitting
// the largest subtree greedily!
struct Shard {
    const Node* node;
    Box4 box;
};

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1) ? argv[1] : ".";
    auto t0 = std::chrono::steady_clock::now();
    Box4 root = {0, SCALE, 0, SCALE, 0, SCALE, 0, 3 * SCALE};
    auto tree = build_tree(root);
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    assert(verify_tree(tree.get(), root));
    std::cout << "Built & independently verified tree: TOTAL LEAVES = " << tree->leaves
              << " in " << std::fixed << std::setprecision(3) << dt << " s!\n";

    // Partition into 8 balanced shards by repeatedly expanding the largest leaf-count split node!
    // Record the top skeleton so Order4OuterTop / Order4Complete can reconstruct the root!
    struct Skeleton {
        bool isShard;
        int shardIdx;
        int dim;
        i64 mid;
        std::unique_ptr<Skeleton> left, right;
        const Node* orig;
        Box4 box;
    };
    auto skel = std::make_unique<Skeleton>();
    skel->isShard = true; skel->orig = tree.get(); skel->box = root;

    std::vector<Skeleton*> active = {skel.get()};
    const int MAX_SHARD_LEAVES = 650;
    while (true) {
        // Find largest split-able active leaf exceeding MAX_SHARD_LEAVES
        int best = -1;
        for (int i = 0; i < (int)active.size(); ++i) {
            if (active[i]->orig->isSplit && active[i]->orig->leaves > MAX_SHARD_LEAVES &&
                (best < 0 || active[i]->orig->leaves > active[best]->orig->leaves))
                best = i;
        }
        if (best < 0) break;
        Skeleton* cur = active[best];
        active.erase(active.begin() + best);
        Box4 B = tighten1_box(cur->box);
        Box4 B1 = B, B2 = B;
        int d = cur->orig->dim; i64 m = cur->orig->mid;
        if (d == 0) { B1.aHi = m; B2.aLo = m; }
        else if (d == 1) { B1.bHi = m; B2.bLo = m; }
        else if (d == 2) { B1.cHi = m; B2.cLo = m; }
        else { B1.kHi = m; B2.kLo = m; }
        cur->isShard = false; cur->dim = d; cur->mid = m;
        cur->left = std::make_unique<Skeleton>();
        cur->left->isShard = true; cur->left->orig = cur->orig->left.get(); cur->left->box = B1;
        cur->right = std::make_unique<Skeleton>();
        cur->right->isShard = true; cur->right->orig = cur->orig->right.get(); cur->right->box = B2;
        active.push_back(cur->left.get());
        active.push_back(cur->right.get());
    }
    const int NUM_SUBS = (int)active.size();
    for (int i = 0; i < NUM_SUBS; ++i) active[i]->shardIdx = i + 1;

    // Bin-pack the NUM_SUBS subtrees (each <= 650 leaves) into 4 balanced Lean files Order4Tree1..4.lean!
    const int NUM_FILES = 4;
    std::vector<std::vector<int>> fileBins(NUM_FILES);
    int binLoad[NUM_FILES] = {};
    std::vector<int> order(NUM_SUBS);
    for (int i = 0; i < NUM_SUBS; ++i) order[i] = i;
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        return active[a]->orig->leaves > active[b]->orig->leaves;
    });
    for (int idx : order) {
        int bmin = 0;
        for (int f = 1; f < NUM_FILES; ++f) if (binLoad[f] < binLoad[bmin]) bmin = f;
        fileBins[bmin].push_back(idx);
        binLoad[bmin] += active[idx]->orig->leaves;
    }
    for (int f = 0; f < NUM_FILES; ++f) {
        std::sort(fileBins[f].begin(), fileBins[f].end());
        std::cout << "  Order4Tree" << (f + 1) << ".lean: " << binLoad[f]
                  << " leaves across " << fileBins[f].size() << " subtrees\n";
        std::string fname = out_dir + "/Order4Tree" + std::to_string(f + 1) + ".lean";
        std::ofstream out(fname);
        out << "import Conjectures.GyiresConjecture20.Order4Outer\n\n";
        out << "namespace GyiresConjecture20\nnamespace Order4\n\n";
        out << "private abbrev E := CertTree.pruneEmpty\n";
        out << "private abbrev U := CertTree.pruneU\n";
        out << "private abbrev D0 := CertTree.pruneDet2 false\n";
        out << "private abbrev D1 := CertTree.pruneDet2 true\n";
        out << "private abbrev P := CertTree.prunePhi1\n";
        out << "private abbrev L := CertTree.leaf\n";
        out << "private abbrev S := CertTree.split\n\n";
        for (int i : fileBins[f]) {
            int sid = active[i]->shardIdx;
            const Box4& bx = active[i]->box;
            out << "def shardBox" << sid << " : Box4 :=\n";
            out << "  ⟨" << bx.aLo << ", " << bx.aHi << ", " << bx.bLo << ", " << bx.bHi << ", "
                << bx.cLo << ", " << bx.cHi << ", " << bx.kLo << ", " << bx.kHi << "⟩\n\n";
            out << "def shardTree" << sid << " : CertTree :=\n  ";
            emit_node(out, active[i]->orig);
            out << "\n\n";
            out << "theorem shardTree" << sid << "_ok : checkTree shardTree" << sid
                << " shardBox" << sid << " = true := by\n  decide\n\n";
        }
        out << "end Order4\nend GyiresConjecture20\n";
        out.close();
    }

    // Write Order4TreeTop.lean importing ONLY Order4Tree1..4.lean!
    std::string topname = out_dir + "/Order4TreeTop.lean";
    std::ofstream tf2(topname);
    tf2 << "import Conjectures.GyiresConjecture20.Order4Outer\n";
    for (int f = 1; f <= NUM_FILES; ++f)
        tf2 << "import Conjectures.GyiresConjecture20.Order4Tree" << f << "\n";
    tf2 << "\nnamespace GyiresConjecture20\nnamespace Order4\n\n";
    tf2 << "def rootCertTree : CertTree :=\n  ";
    std::function<void(const Skeleton*)> emit_skel2 = [&](const Skeleton* s) {
        if (s->isShard) tf2 << "shardTree" << s->shardIdx;
        else {
            tf2 << "(CertTree.split " << s->dim << " " << s->mid << " ";
            emit_skel2(s->left.get()); tf2 << " "; emit_skel2(s->right.get()); tf2 << ")";
        }
    };
    emit_skel2(skel.get());
    tf2 << "\n\n";
    tf2 << "private lemma checkTree_split_true (d : Nat) (m : Int) (l r : CertTree) (B : Box4)\n";
    tf2 << "    (hl : checkTree l (splitLeft (tighten1 B) d m) = true)\n";
    tf2 << "    (hr : checkTree r (splitRight (tighten1 B) d m) = true) :\n";
    tf2 << "    checkTree (CertTree.split d m l r) B = true := by\n";
    tf2 << "  simp [checkTree, hl, hr]\n\n";
    tf2 << "theorem rootCertTree_ok : checkTree rootCertTree rootBox = true := by\n";
    tf2 << "  unfold rootCertTree\n";
    std::function<void(const Skeleton*, int)> emit_proof = [&](const Skeleton* s, int indent) {
        std::string sp(indent, ' ');
        if (s->isShard) {
            tf2 << sp << "have hbox : _ = shardBox" << s->shardIdx << " := by decide\n";
            tf2 << sp << "rw [hbox]; exact shardTree" << s->shardIdx << "_ok\n";
        } else {
            tf2 << sp << "refine checkTree_split_true _ _ _ _ _ ?_ ?_\n";
            tf2 << sp << "·\n";
            emit_proof(s->left.get(), indent + 2);
            tf2 << sp << "·\n";
            emit_proof(s->right.get(), indent + 2);
        }
    };
    emit_proof(skel.get(), 2);
    tf2 << "\nend Order4\nend GyiresConjecture20\n";
    tf2.close();
    std::cout << "Wrote Order4Tree1..4.lean and Order4TreeTop.lean to " << out_dir << "!\n";
    return 0;
}
