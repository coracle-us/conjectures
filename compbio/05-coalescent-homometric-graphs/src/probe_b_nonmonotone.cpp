// Probe B: Non-Monotone Read-Span Phase Transitions & Repeat-Explosion Jumps
// Exact __int128 rational arithmetic across Centroid, Left-Anchor, Gap-Deletion, and Span-Aware coalescence.

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using i128 = __int128_t;

i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

struct Frac {
    i128 num = 0;
    i128 den = 1;

    Frac() = default;
    Frac(int64_t n) : num(n), den(1) {}
    Frac(i128 n, i128 d) {
        assert(d != 0);
        if (d < 0) { n = -n; d = -d; }
        i128 g = gcd128(n, d);
        num = n / g;
        den = d / g;
    }

    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Frac& o) const { return !(*this == o); }
    bool operator<(const Frac& o) const { return num * o.den < o.num * den; }
    bool operator<=(const Frac& o) const { return num * o.den <= o.num * den; }
    bool operator>(const Frac& o) const { return o < *this; }
    bool operator>=(const Frac& o) const { return o <= *this; }

    Frac operator+(const Frac& o) const { return Frac(num * o.den + o.num * den, den * o.den); }
    Frac operator-(const Frac& o) const { return Frac(num * o.den - o.num * den, den * o.den); }
    Frac operator*(int64_t k) const { return Frac(num * k, den); }
    Frac operator/(int64_t k) const { return Frac(num, den * k); }

    double to_double() const { return static_cast<double>(num) / static_cast<double>(den); }

    std::string str() const {
        auto i128_to_str = [](i128 v) {
            if (v == 0) return std::string("0");
            bool neg = v < 0;
            if (neg) v = -v;
            std::string s;
            while (v > 0) { s.push_back(static_cast<char>('0' + (v % 10))); v /= 10; }
            if (neg) s.push_back('-');
            std::reverse(s.begin(), s.end());
            return s;
        };
        if (den == 1) return i128_to_str(num);
        return i128_to_str(num) + "/" + i128_to_str(den);
    }
};

struct RawGenome {
    // Strictly increasing site coordinates x[0] < x[1] < ... < x[M-1], colors[i] >= 1
    std::vector<Frac> x;
    std::vector<int> colors;
};

struct RationalIntervalMap {
    std::vector<int> colors;
    std::vector<Frac> gaps;

    int num_sites() const { return static_cast<int>(colors.size()); }

    RationalIntervalMap reversed() const {
        RationalIntervalMap r;
        r.colors.assign(colors.rbegin(), colors.rend());
        r.gaps.assign(gaps.rbegin(), gaps.rend());
        return r;
    }

    RationalIntervalMap canonical() const {
        RationalIntervalMap r = reversed();
        if (r.colors < colors || (r.colors == colors && r.gaps < gaps)) return r;
        return *this;
    }

    bool operator==(const RationalIntervalMap& o) const {
        return colors == o.colors && gaps == o.gaps;
    }
};

enum class CoalesceMode {
    CENTROID_SINGLE_LINKAGE,
    LEFT_ANCHOR_SINGLE_LINKAGE,
    GAP_DELETION_SINGLE_LINKAGE,
    SPAN_AWARE_CENTROID
};

// Coalesce raw sites with strict threshold `< delta` (for delta == 0, no sites merge since x is strictly increasing)
RationalIntervalMap coalesce(const RawGenome& G, Frac delta, CoalesceMode mode) {
    int M = static_cast<int>(G.x.size());
    assert(M >= 1);
    if (mode == CoalesceMode::GAP_DELETION_SINGLE_LINKAGE) {
        RationalIntervalMap res;
        int cur_c = G.colors[0];
        for (int i = 1; i < M; ++i) {
            Frac gap = G.x[i] - G.x[i - 1];
            if (gap < delta) {
                cur_c |= G.colors[i];
            } else {
                res.colors.push_back(cur_c);
                res.gaps.push_back(gap);
                cur_c = G.colors[i];
            }
        }
        res.colors.push_back(cur_c);
        return res;
    }

    std::vector<Frac> cl_pos;
    std::vector<int> cl_col;

    int i = 0;
    while (i < M) {
        int j = i;
        int mask = G.colors[i];
        Frac sum_x = G.x[i];
        while (j + 1 < M) {
            bool merge = false;
            if (mode == CoalesceMode::SPAN_AWARE_CENTROID) {
                merge = (G.x[j + 1] - G.x[i]) < delta;
            } else {
                merge = (G.x[j + 1] - G.x[j]) < delta;
            }
            if (!merge) break;
            ++j;
            mask |= G.colors[j];
            sum_x = sum_x + G.x[j];
        }
        int cnt = j - i + 1;
        if (mode == CoalesceMode::LEFT_ANCHOR_SINGLE_LINKAGE) {
            cl_pos.push_back(G.x[i]);
        } else {
            cl_pos.push_back(sum_x / cnt);
        }
        cl_col.push_back(mask);
        i = j + 1;
    }

    RationalIntervalMap res;
    res.colors = cl_col;
    for (size_t k = 0; k + 1 < cl_pos.size(); ++k) {
        res.gaps.push_back(cl_pos[k + 1] - cl_pos[k]);
    }
    return res;
}

// Scale RationalIntervalMap by 2 * LCM(denominators) into exact even-integer coordinates,
// apply our verified exact O(m^4) Probe A theorem, and divide back by 2 * LCM!
Frac compute_exact_W_star(const RationalIntervalMap& RM) {
    int m = RM.num_sites();
    if (m <= 1) return Frac(0);

    i128 lcm_den = 1;
    for (const auto& g : RM.gaps) {
        i128 gd = gcd128(lcm_den, g.den);
        lcm_den = (lcm_den / gd) * g.den;
    }
    i128 scale = 2 * lcm_den; // Every scaled gap is an even integer >= 2

    std::vector<int> C = RM.colors;
    std::vector<i128> G;
    G.reserve(m);
    i128 max_gap = 0;
    i128 total_len = 0;
    for (const auto& g : RM.gaps) {
        i128 sg = g.num * (scale / g.den);
        assert(sg >= 2);
        G.push_back(sg);
        if (sg > max_gap) max_gap = sg;
        total_len += sg;
    }
    const i128 INF = 2 * total_len + max_gap;
    G.push_back(INF);

    auto mod = [m](int x) { return (x % m + m) % m; };

    struct IntMap {
        std::vector<int> colors;
        std::vector<i128> gaps;
        IntMap canonical() const {
            IntMap r;
            r.colors.assign(colors.rbegin(), colors.rend());
            r.gaps.assign(gaps.rbegin(), gaps.rend());
            if (r.colors < colors || (r.colors == colors && r.gaps < gaps)) return r;
            return *this;
        }
        bool operator==(const IntMap& o) const { return colors == o.colors && gaps == o.gaps; }
    };

    IntMap orig_int{RM.colors, std::vector<i128>(G.begin(), G.begin() + (m - 1))};
    IntMap can_orig = orig_int.canonical();

    i128 best = max_gap;

    // 1. Inverted-repeat flips (Move I)
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            for (int r = 1; r <= m / 2; ++r) {
                if (C[mod(i + r - 1)] != C[mod(j - (r - 1))]) break;
                if (r >= 2 && G[mod(i + r - 2)] != G[mod(j - (r - 1))]) break;

                int start2 = mod(j - r + 1);
                int dist = mod(start2 - i);
                if (dist < r || dist > m - r) continue;

                int gaps_arc1 = dist - r + 1;
                int gaps_arc2 = m - dist - r + 1;
                if (gaps_arc1 == 1 || gaps_arc2 == 1) continue;

                i128 ext1 = std::min(G[mod(i + r - 1)], G[mod(j - r)]);
                i128 ext2 = std::min(G[mod(i - 1)], G[mod(j)]);
                i128 span_sites = 0;
                for (int t = 0; t < r - 1; ++t) span_sites += G[mod(i + t)];
                i128 len = ext1 + span_sites + ext2;
                if (len <= best) continue;

                std::vector<int> C2 = C;
                std::vector<i128> G2 = G;
                int num_y1_sites = gaps_arc1 - 1;
                for (int t = 0; t < num_y1_sites; ++t) C2[mod(i + r + t)] = C[mod(j - r - t)];
                for (int t = 0; t < gaps_arc1; ++t) G2[mod(i + r - 1 + t)] = G[mod(j - r - t)];

                int inf_idx = -1;
                for (int k = 0; k < m; ++k) if (G2[k] == INF) { inf_idx = k; break; }
                if (inf_idx == -1) continue;

                IntMap M2;
                for (int t = 0; t < m; ++t) {
                    int idx = mod(inf_idx + 1 + t);
                    M2.colors.push_back(C2[idx]);
                    if (t < m - 1) M2.gaps.push_back(G2[idx]);
                }
                if (!(M2.canonical() == can_orig)) best = len;
            }
        }
    }

    // 2. Direct interleaved & shared-anchor transpositions (Move II)
    struct FRep { int i1, i2, r; i128 eff_len; };
    std::vector<FRep> freps;
    for (int i1 = 0; i1 < m; ++i1) {
        for (int i2 = i1 + 1; i2 < m; ++i2) {
            int r_max = 0;
            for (int r = 1; r <= m; ++r) {
                if (C[mod(i1 + r - 1)] != C[mod(i2 + r - 1)]) break;
                if (r >= 2 && G[mod(i1 + r - 2)] != G[mod(i2 + r - 2)]) break;
                r_max = r;
            }
            if (r_max >= 1) {
                i128 span_sites = 0;
                for (int t = 0; t < r_max - 1; ++t) span_sites += G[mod(i1 + t)];
                i128 ext_l = std::min(G[mod(i1 - 1)], G[mod(i2 - 1)]);
                i128 ext_r = std::min(G[mod(i1 + r_max - 1)], G[mod(i2 + r_max - 1)]);
                freps.push_back({i1, i2, r_max, ext_l + span_sites + ext_r});
            }
        }
    }

    std::vector<i128> pos(m, 0);
    for (int k = 1; k < m; ++k) pos[k] = pos[k - 1] + G[k - 1];
    const i128 C_len = pos[m - 1] + G[m - 1];
    auto modC = [C_len](i128 x) { i128 r = x % C_len; return r < 0 ? r + C_len : r; };
    auto in_open_C = [C_len](i128 s, i128 x, i128 e) {
        i128 de = (e - s + C_len) % C_len;
        i128 dx = (x - s + C_len) % C_len;
        return dx > 0 && dx < de;
    };

    auto swap_arcs = [&](i128 p1, i128 q1, i128 p2, i128 q2) -> IntMap {
        struct AS { i128 off; int col; };
        auto get_arc = [&](i128 a, i128 b, i128& d_out) {
            d_out = modC(b - a);
            std::vector<AS> res;
            if (d_out == 0) return res;
            for (int k = 0; k < m; ++k) {
                i128 d = modC(pos[k] - a);
                if (d == 0) d = C_len;
                if (d >= 1 && d <= d_out) res.push_back({d, C[k]});
            }
            std::sort(res.begin(), res.end(), [](const AS& x, const AS& y) { return x.off < y.off; });
            return res;
        };
        i128 d1, d2, d3, d4;
        auto A1 = get_arc(p1, q1, d1);
        auto A2 = get_arc(q1, p2, d2);
        auto A3 = get_arc(p2, q2, d3);
        auto A4 = get_arc(q2, p1, d4);
        if (d1 + d2 + d3 + d4 != C_len) return orig_int;
        if (A1.size() + A2.size() + A3.size() + A4.size() != static_cast<size_t>(m)) return orig_int;

        std::vector<std::pair<i128, int>> ns;
        ns.reserve(m);
        i128 cur = 0;
        auto push = [&](const std::vector<AS>& A, i128 d) {
            for (const auto& s : A) ns.push_back({cur + s.off, s.col});
            cur += d;
        };
        push(A3, d3); push(A2, d2); push(A1, d1); push(A4, d4);

        std::vector<int> C2(m);
        std::vector<i128> G2(m);
        int inf_pos = -1;
        for (int k = 0; k < m; ++k) {
            C2[k] = ns[k].second;
            i128 nxt = (k + 1 < m) ? ns[k + 1].first : (ns[0].first + C_len);
            G2[k] = nxt - ns[k].first;
            if (G2[k] <= 0) return orig_int;
            if (G2[k] == INF) inf_pos = k;
        }
        if (inf_pos == -1) return orig_int;
        IntMap res;
        for (int t = 0; t < m; ++t) {
            int idx = mod(inf_pos + 1 + t);
            res.colors.push_back(C2[idx]);
            if (t < m - 1) res.gaps.push_back(G2[idx]);
        }
        return res;
    };

    for (size_t u = 0; u < freps.size(); ++u) {
        for (size_t v = u + 1; v < freps.size(); ++v) {
            i128 L = std::min(freps[u].eff_len, freps[v].eff_len);
            if (L <= best) continue;

            i128 ext_lu = std::min(G[mod(freps[u].i1 - 1)], G[mod(freps[u].i2 - 1)]);
            i128 ext_lv = std::min(G[mod(freps[v].i1 - 1)], G[mod(freps[v].i2 - 1)]);
            i128 cut_u = std::min(ext_lu, L - 1);
            i128 cut_v = std::min(ext_lv, L - 1);

            i128 s1 = modC(pos[freps[u].i1] - cut_u);
            i128 s2 = modC(pos[freps[u].i2] - cut_u);
            i128 t1 = modC(pos[freps[v].i1] - cut_v);
            i128 t2 = modC(pos[freps[v].i2] - cut_v);

            auto try_sw = [&](i128 p1, i128 q1, i128 p2, i128 q2) {
                IntMap M2 = swap_arcs(p1, q1, p2, q2);
                if (!(M2.canonical() == can_orig)) { best = L; return true; }
                return false;
            };
            if (in_open_C(s1, t1, s2) && in_open_C(s2, t2, s1) && try_sw(s1, t1, s2, t2)) continue;
            if (in_open_C(s1, t2, s2) && in_open_C(s2, t1, s1) && try_sw(s1, t2, s2, t1)) continue;

            auto try_sh = [&](i128 x, i128 y, i128 z) {
                if (x == y || y == z || z == x) return false;
                return in_open_C(x, y, z) ? try_sw(x, y, z, z) : try_sw(y, x, z, z);
            };
            if (s1 == t1 && try_sh(s2, t2, s1)) continue;
            if (s1 == t2 && try_sh(s2, t1, s1)) continue;
            if (s2 == t1 && try_sh(s1, t2, s2)) continue;
            if (s2 == t2 && try_sh(s1, t1, s2)) continue;
        }
    }

    return Frac(best, scale);
}

int main() {
    std::cout << "=== PROBE B.1: 4-PHASE OSCILLATORY 1-COLOR CHROMOSOME (CENTROID COALESCENCE) ===\n";
    {
        // Build explicit 1-color chromosome G with N = 12 loci in Region 1 (spaced by irregular ~5000 bp)
        // and N = 12 reversed loci in Region 2, bounding an asymmetric core Y = (3100, 4700)!
        RawGenome G;
        auto add_site = [&](int64_t coord, int col = 1) {
            G.x.push_back(Frac(coord));
            G.colors.push_back(col);
        };

        // Left flank X: anchor at 1000
        add_site(1000);

        // Region 1: 10 loci at base positions b_k, each locus has 2 sites {b_k, b_k + 300} (centroid b_k + 150)
        std::vector<int64_t> spacing = {5100, 5300, 5700, 6100, 5200, 5900, 6300, 5400, 6000};
        std::vector<int64_t> b(10);
        b[0] = 7000; // gap from 1000 is 6000
        for (int k = 0; k < 9; ++k) b[k + 1] = b[k] + spacing[k];

        for (int k = 0; k < 10; ++k) {
            add_site(b[k]);
            add_site(b[k] + 300);
        }

        // Asymmetric core Y after b[9] + 300:
        // Put core site at centroid-distance 4800 from (b[9]+150), then distance 7900 to reversed Region 2's first centroid!
        int64_t c1_last_cent = b[9] + 150;
        int64_t y_mid = c1_last_cent + 4800;
        add_site(y_mid);
        int64_t c2_first_cent = y_mid + 7900; // 4800 != 7900 -> asymmetric core!

        // Region 2: reversed spacing! Centroids at d_0 < d_1 < ... < d_9 where d_{k+1} - d_k = spacing[8 - k]
        // Each locus around centroid C_k = y_k + 150 has 4 sites: {y_k - 45, y_k + 45, y_k + 255, y_k + 345}
        // Check: pair centroids at delta in (90, 210] are y_k and y_k + 300 (centroid of pair = y_k + 150 = C_k!)
        // Check: 4-site centroid at delta > 210 is ((y_k-45)+(y_k+45)+(y_k+255)+(y_k+345))/4 = y_k + 150 = C_k!
        std::vector<int64_t> cent2(10);
        cent2[0] = c2_first_cent;
        for (int k = 0; k < 9; ++k) cent2[k + 1] = cent2[k] + spacing[8 - k];

        for (int k = 0; k < 10; ++k) {
            int64_t yk = cent2[k] - 150;
            add_site(yk - 45);
            add_site(yk + 45);
            add_site(yk + 255);
            add_site(yk + 345);
        }

        // Right flank Z: anchor at cent2[9] + 8500 (note 8500 != 6150 left centroid flank!)
        add_site(cent2[9] + 8500);

        std::vector<int64_t> test_deltas = {0, 50, 90, 91, 150, 210, 211, 250, 300, 301, 350, 1000};
        for (int64_t d : test_deltas) {
            auto M = coalesce(G, Frac(d), CoalesceMode::CENTROID_SINGLE_LINKAGE);
            Frac w = compute_exact_W_star(M);
            std::cout << "  delta = " << std::setw(4) << d
                      << " | coalesced_sites = " << std::setw(2) << M.num_sites()
                      << " | W*(G, delta) = " << std::setw(10) << w.str()
                      << " (" << std::fixed << std::setprecision(1) << w.to_double() << " bp)\n";
        }
    }

    std::cout << "\n=== PROBE B.2: MINIMAL WITNESS SEARCH (STRICT DROP W*(G, d2) < W*(G, d1) FOR d1 < d2) ===\n";
    // Search across all 4 coalescence modes for:
    // (a) Minimal raw site count M with drop from d1 = 0 to d2 > 0 (while coalesced sites at d2 >= 4)
    // (b) Minimal raw site count M with large drop ratio W*(d1) / W*(d2) (for any 0 <= d1 < d2, coalesced sites at d2 >= 5)
    std::mt19937_64 rng(42);
    const char* mode_names[4] = {
        "CENTROID_SINGLE_LINKAGE",
        "LEFT_ANCHOR_SINGLE_LINKAGE",
        "GAP_DELETION_SINGLE_LINKAGE",
        "SPAN_AWARE_CENTROID"
    };
    CoalesceMode modes[4] = {
        CoalesceMode::CENTROID_SINGLE_LINKAGE,
        CoalesceMode::LEFT_ANCHOR_SINGLE_LINKAGE,
        CoalesceMode::GAP_DELETION_SINGLE_LINKAGE,
        CoalesceMode::SPAN_AWARE_CENTROID
    };

    for (int mi = 0; mi < 4; ++mi) {
        CoalesceMode mode = modes[mi];
        double best_drop_from_zero_ratio = 1.0;
        RawGenome best_zero_G;
        int64_t best_zero_d2 = -1;
        Frac best_zero_w0, best_zero_w2;

        double best_any_drop_ratio = 1.0;
        RawGenome best_any_G;
        int64_t best_any_d1 = -1, best_any_d2 = -1;
        Frac best_any_w1, best_any_w2;

        double best_jump_up_ratio = 1.0;
        int64_t best_up_d1 = -1, best_up_d2 = -1;
        Frac best_up_w1, best_up_w2;

        for (int trial = 0; trial < 2500; ++trial) {
            // Generate structured chromosomes with micro-gaps in {1, 2, 3} and macro-gaps in {10, 20, 30, 50}
            RawGenome G;
            int num_colors = (trial % 2 == 0) ? 1 : 2;
            int half_blocks = 3 + (trial % 4); // 3 to 6 macro blocks per arm
            std::vector<int64_t> arm_gaps;
            std::vector<int> arm_cols;
            for (int b = 0; b < half_blocks; ++b) {
                int64_t g = (b % 2 == 0) ? (15 + 5 * (rng() % 4)) : (1 + (rng() % 4));
                arm_gaps.push_back(g);
                arm_cols.push_back(1 + static_cast<int>(rng() % num_colors));
            }
            arm_cols.push_back(1 + static_cast<int>(rng() % num_colors));

            // Build G = left_flank + arm1 + asym_core + rev(arm1_perturbed_or_exact) + right_flank
            int64_t cur_x = 0;
            auto push_pt = [&](int col, int64_t step_before) {
                cur_x += step_before;
                G.x.push_back(Frac(cur_x));
                G.colors.push_back(col);
            };
            G.x.push_back(Frac(0));
            G.colors.push_back(1 + static_cast<int>(rng() % num_colors));

            // Optional left micro-neighbor
            if (rng() % 2 == 0) push_pt(1 + static_cast<int>(rng() % num_colors), 1 + (rng() % 3));
            else push_pt(1 + static_cast<int>(rng() % num_colors), 12 + (rng() % 10));

            // Arm 1
            for (size_t k = 0; k < arm_gaps.size(); ++k) {
                push_pt(arm_cols[k + 1], arm_gaps[k]);
            }
            // Asymmetric core
            push_pt(1, 11 + (rng() % 7));
            push_pt(num_colors, 19 + (rng() % 9));

            // Arm 2 (either exact reversal of Arm 1 for d1=0 drop, or micro-perturbed reversal)
            bool exact_rev = (trial % 2 == 0);
            for (int k = static_cast<int>(arm_gaps.size()) - 1; k >= 0; --k) {
                int64_t g = arm_gaps[k];
                if (!exact_rev && g <= 4 && (rng() % 2 == 0)) {
                    g = 1 + (rng() % 4);
                }
                push_pt(arm_cols[k], g);
            }
            // Right flank
            push_pt(1, 14 + (rng() % 15));

            std::vector<int64_t> ds = {0, 2, 3, 4, 5};
            std::vector<Frac> ws(ds.size());
            std::vector<int> ms(ds.size());
            for (size_t di = 0; di < ds.size(); ++di) {
                auto M = coalesce(G, Frac(ds[di]), mode);
                ws[di] = compute_exact_W_star(M);
                ms[di] = M.num_sites();
            }

            // Check drop from d=0
            for (size_t di = 1; di < ds.size(); ++di) {
                if (ms[di] >= 5 && ws[di] < ws[0] && ws[di].num > 0) {
                    double ratio = ws[0].to_double() / ws[di].to_double();
                    if (ratio > best_drop_from_zero_ratio) {
                        best_drop_from_zero_ratio = ratio;
                        best_zero_G = G;
                        best_zero_d2 = ds[di];
                        best_zero_w0 = ws[0];
                        best_zero_w2 = ws[di];
                    }
                }
            }
            // Check any d1 < d2 drop and jump
            for (size_t i = 0; i < ds.size(); ++i) {
                for (size_t j = i + 1; j < ds.size(); ++j) {
                    if (ms[j] >= 5 && ws[j] < ws[i] && ws[j].num > 0) {
                        double ratio = ws[i].to_double() / ws[j].to_double();
                        if (ratio > best_any_drop_ratio) {
                            best_any_drop_ratio = ratio;
                            best_any_G = G;
                            best_any_d1 = ds[i]; best_any_d2 = ds[j];
                            best_any_w1 = ws[i]; best_any_w2 = ws[j];
                        }
                    }
                    if (ms[j] >= 5 && ws[j] > ws[i] && ws[i].num > 0) {
                        double ratio = ws[j].to_double() / ws[i].to_double();
                        if (ratio > best_jump_up_ratio) {
                            best_jump_up_ratio = ratio;
                            best_up_d1 = ds[i]; best_up_d2 = ds[j];
                            best_up_w1 = ws[i]; best_up_w2 = ws[j];
                        }
                    }
                }
            }
        }

        std::cout << "Mode: " << mode_names[mi] << "\n"
                  << "  Max drop from delta=0: " << std::fixed << std::setprecision(3) << best_drop_from_zero_ratio
                  << "x (" << best_zero_w0.str() << " -> " << best_zero_w2.str() << " at delta=" << best_zero_d2 << ", raw M=" << best_zero_G.x.size() << ")\n"
                  << "  Max drop any d1<d2:    " << best_any_drop_ratio
                  << "x (" << best_any_w1.str() << " -> " << best_any_w2.str() << " at " << best_any_d1 << "->" << best_any_d2 << ", raw M=" << best_any_G.x.size() << ")\n"
                  << "  Max jump up d1<d2:     " << best_jump_up_ratio
                  << "x (" << best_up_w1.str() << " -> " << best_up_w2.str() << " at " << best_up_d1 << "->" << best_up_d2 << ")\n";
    }

    return 0;
}
