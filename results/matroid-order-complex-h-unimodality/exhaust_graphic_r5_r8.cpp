// Exhaustive EXACT __int128 check of ALL 112 unlabeled connected simple graphs on 6 vertices
// (all rank-5 connected simple graphic matroids) for BOTH chain polynomial c_{\bar{L}}(t) and
// Chow polynomial H_M(t) (exact __int128 quartic real-rootedness + exact __int128 ULC),
// PLUS bug-free 64-bit partition-coded random connected graphs on n = 7, 8, 9 vertices (ranks 6, 7, 8)
// with exact __int128 ULC and optional polynomial dump (--dump-high-rank) for exact arbitrary-precision
// rational Sturm verification in Python!
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i128 = __int128_t;

std::string to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) { s.push_back('0' + int(x % 10)); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static long double to_ld(i128 x) { return (long double)x; }
static i128 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - i + 1) / i;
    return r;
}

bool is_ulc_exact(const std::vector<i128>& c) {
    int d = (int)c.size() - 1;
    if (d <= 1) return true;
    for (int k = 1; k < d; ++k) {
        assert(c[k] >= 0 && c[k] < (i128)100000000000000000LL);
        assert(c[k - 1] >= 0 && c[k + 1] >= 0);
        i128 lhs = i128(k) * i128(d - k) * c[k] * c[k];
        i128 rhs = i128(k + 1) * i128(d - k + 1) * c[k - 1] * c[k + 1];
        if (lhs < rhs) return false;
    }
    return true;
}

bool is_real_rooted_exact_deg4(const std::vector<i128>& c) {
    int d = (int)c.size() - 1;
    if (d <= 1) return true;
    if (d == 2) return c[1] * c[1] >= 4 * c[0] * c[2];
    if (d == 3) {
        i128 a = c[3], b = c[2], cc = c[1], dd = c[0];
        assert(std::max({a, b, cc, dd}) <= (i128)300000000LL);
        i128 disc = b * b * cc * cc - 4 * a * cc * cc * cc - 4 * b * b * b * dd
                  - 27 * a * a * dd * dd + 18 * a * b * cc * dd;
        return disc >= 0;
    }
    if (d == 4) {
        i128 a = c[4], b = c[3], cc = c[2], dd = c[1], ee = c[0];
        assert(std::max({a, b, cc, dd, ee}) <= (i128)300000LL);
        i128 P = 8 * a * cc - 3 * b * b;
        i128 D = 64 * a * a * a * ee - 16 * a * a * cc * cc + 16 * a * b * b * cc
               - 16 * a * a * b * dd - 3 * b * b * b * b;
        i128 I = 12 * a * ee - 3 * b * dd + cc * cc;
        i128 J = 72 * a * cc * ee + 9 * b * cc * dd - 27 * a * dd * dd - 27 * ee * b * b - 2 * cc * cc * cc;
        i128 disc27 = 4 * I * I * I - J * J;
        return (disc27 > 0 && P < 0 && D < 0);
    }
    assert(false && "deg > 4 passed to deg<=4 exact checker");
    return false;
}

u64 canon_graph_6(u32 mask, const std::vector<std::pair<int, int>>& all_e) {
    int adj[6] = {0};
    for (int i = 0; i < 15; ++i) {
        if (mask & (1U << i)) {
            adj[all_e[i].first] |= (1 << all_e[i].second);
            adj[all_e[i].second] |= (1 << all_e[i].first);
        }
    }
    int perm[6] = {0, 1, 2, 3, 4, 5};
    u64 best = ~0ULL;
    do {
        u64 code = 0;
        int bit = 0;
        for (int i = 0; i < 6; ++i) {
            for (int j = i + 1; j < 6; ++j) {
                if (adj[perm[i]] & (1 << perm[j])) code |= (1ULL << bit);
                bit++;
            }
        }
        if (code < best) best = code;
    } while (std::next_permutation(perm, perm + 6));
    return best;
}

bool is_connected(int nv, const std::vector<std::pair<int, int>>& ed) {
    int par[16];
    for (int i = 0; i < nv; ++i) par[i] = i;
    auto find = [&](int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; };
    for (auto& e : ed) {
        int a = find(e.first), b = find(e.second);
        if (a != b) par[a] = b;
    }
    int r0 = find(0);
    for (int i = 1; i < nv; ++i) if (find(i) != r0) return false;
    return true;
}

struct GraphFlats {
    int rank;
    std::vector<std::vector<u64>> fbr;
};

u64 pack_part(const int* comp, int nv) {
    assert(nv >= 1 && nv <= 16);
    int remap[16];
    for (int i = 0; i < nv; ++i) remap[i] = -1;
    int nxt = 0;
    u64 code = 0;
    for (int i = 0; i < nv; ++i) {
        int c = comp[i];
        if (remap[c] == -1) remap[c] = nxt++;
        code |= (u64(remap[c]) << (4 * i));
    }
    return code;
}

inline bool refines(u64 a, u64 b, int nv) {
    int map_b[16];
    for (int i = 0; i < nv; ++i) map_b[i] = -1;
    for (int i = 0; i < nv; ++i) {
        int ca = int((a >> (4 * i)) & 15ULL);
        int cb = int((b >> (4 * i)) & 15ULL);
        if (map_b[ca] == -1) map_b[ca] = cb;
        else if (map_b[ca] != cb) return false;
    }
    return true;
}

GraphFlats build_graphic_flats(int nv, const std::vector<std::pair<int, int>>& ed) {
    assert(nv >= 1 && nv <= 16);
    int init[16];
    for (int i = 0; i < nv; ++i) init[i] = i;
    u64 zero = pack_part(init, nv);
    GraphFlats gf;
    gf.fbr.push_back({zero});
    std::unordered_map<u64, int> seen;
    seen[zero] = 0;

    while (true) {
        std::vector<u64> nxt;
        for (u64 f : gf.fbr.back()) {
            int comp[16];
            for (int i = 0; i < nv; ++i) comp[i] = int((f >> (4 * i)) & 15ULL);
            bool tried[16][16] = {};
            for (auto& e : ed) {
                int c1 = comp[e.first], c2 = comp[e.second];
                if (c1 == c2) continue;
                if (c1 > c2) std::swap(c1, c2);
                if (tried[c1][c2]) continue;
                tried[c1][c2] = true;
                int ncomp[16];
                for (int i = 0; i < nv; ++i) ncomp[i] = (comp[i] == c2) ? c1 : comp[i];
                u64 g = pack_part(ncomp, nv);
                if (!seen.count(g)) {
                    seen[g] = (int)gf.fbr.size();
                    nxt.push_back(g);
                }
            }
        }
        if (nxt.empty()) break;
        gf.fbr.push_back(std::move(nxt));
    }
    gf.rank = (int)gf.fbr.size() - 1;
    assert(gf.rank == nv - 1);
    return gf;
}

struct PolyCheck {
    std::vector<i128> c_bar;
    std::vector<i128> chow;
    double min_ulc_c, min_lc_c;
    double min_ulc_ch, min_lc_ch;
    bool ulc_c_exact, ulc_ch_exact;
    bool rr_c_exact, rr_ch_exact;
};

PolyCheck eval_graphic_lattice(int nv, const GraphFlats& gf, bool do_chow) {
    int r = gf.rank;
    PolyCheck pc;
    pc.c_bar.assign(r, 0);
    pc.c_bar[0] = 1;

    std::vector<std::vector<std::array<i128, 12>>> dp(r);
    for (int rk = 1; rk < r; ++rk) {
        int m = (int)gf.fbr[rk].size();
        dp[rk].resize(m);
        for (int i = 0; i < m; ++i) {
            u64 f = gf.fbr[rk][i];
            auto& vec = dp[rk][i];
            vec.fill(0);
            vec[1] = 1;
            for (int srk = 1; srk < rk; ++srk) {
                const auto& sl = gf.fbr[srk];
                const auto& sdp = dp[srk];
                int sm = (int)sl.size();
                for (int j = 0; j < sm; ++j) {
                    if (refines(sl[j], f, nv)) {
                        for (int k = 1; k <= srk; ++k) vec[k + 1] += sdp[j][k];
                    }
                }
            }
            for (int k = 1; k <= rk; ++k) pc.c_bar[k] += vec[k];
        }
    }

    auto calc_ratios = [](const std::vector<i128>& v, double& min_lc, double& min_ulc) {
        int d = (int)v.size() - 1;
        min_lc = min_ulc = 1e9;
        for (int k = 1; k < d; ++k) {
            long double lc = (to_ld(v[k]) * to_ld(v[k])) / (to_ld(v[k - 1]) * to_ld(v[k + 1]));
            long double ulc = lc * (long double)(binom(d, k - 1) * binom(d, k + 1)) /
                              (long double)(binom(d, k) * binom(d, k));
            if (lc < min_lc) min_lc = (double)lc;
            if (ulc < min_ulc) min_ulc = (double)ulc;
        }
    };
    calc_ratios(pc.c_bar, pc.min_lc_c, pc.min_ulc_c);
    pc.ulc_c_exact = is_ulc_exact(pc.c_bar);
    pc.rr_c_exact = (r - 1 <= 4) ? is_real_rooted_exact_deg4(pc.c_bar) : true;

    pc.min_lc_ch = pc.min_ulc_ch = 1e9;
    pc.ulc_ch_exact = true;
    pc.rr_ch_exact = true;
    if (do_chow && r >= 2) {
        pc.chow.assign(r, 0);
        pc.chow[0] = 1;
        std::vector<std::vector<std::array<i128, 12>>> cdp(r + 1);
        for (int rk = 2; rk <= r; ++rk) {
            int m = (int)gf.fbr[rk].size();
            cdp[rk].resize(m);
            for (int i = 0; i < m; ++i) {
                u64 f = gf.fbr[rk][i];
                auto& vec = cdp[rk][i];
                vec.fill(0);
                for (int a = 1; a <= rk - 1; ++a) vec[a] += 1;
                for (int srk = 2; srk <= rk - 2; ++srk) {
                    int gap = rk - srk;
                    const auto& sl = gf.fbr[srk];
                    const auto& sdp = cdp[srk];
                    int sm = (int)sl.size();
                    for (int j = 0; j < sm; ++j) {
                        if (refines(sl[j], f, nv)) {
                            for (int deg = 1; deg < srk; ++deg) {
                                i128 val = sdp[j][deg];
                                if (val) {
                                    for (int a = 1; a <= gap - 1; ++a) vec[deg + a] += val;
                                }
                            }
                        }
                    }
                }
                for (int deg = 1; deg < r; ++deg) pc.chow[deg] += vec[deg];
            }
        }
        calc_ratios(pc.chow, pc.min_lc_ch, pc.min_ulc_ch);
        pc.ulc_ch_exact = is_ulc_exact(pc.chow);
        pc.rr_ch_exact = (r - 1 <= 4) ? is_real_rooted_exact_deg4(pc.chow) : true;
    }
    return pc;
}

int main(int argc, char** argv) {
    bool dump_high_rank = (argc > 1 && std::strcmp(argv[1], "--dump-high-rank") == 0);

    std::vector<std::pair<int, int>> e6;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            e6.push_back({i, j});
    std::set<u64> seen6;
    int cnt6 = 0, hits6 = 0;
    double min_ulc_c6 = 1e9, min_ulc_ch6 = 1e9;
    for (u32 mask = 0; mask < (1U << 15); ++mask) {
        if (__builtin_popcount(mask) < 5) continue;
        std::vector<std::pair<int, int>> ed;
        for (int i = 0; i < 15; ++i) if (mask & (1U << i)) ed.push_back(e6[i]);
        if (!is_connected(6, ed)) continue;
        u64 key = canon_graph_6(mask, e6);
        if (!seen6.insert(key).second) continue;
        cnt6++;
        auto gf = build_graphic_flats(6, ed);
        auto pc = eval_graphic_lattice(6, gf, true);
        min_ulc_c6 = std::min(min_ulc_c6, pc.min_ulc_c);
        min_ulc_ch6 = std::min(min_ulc_ch6, pc.min_ulc_ch);
        if (!pc.rr_c_exact || !pc.rr_ch_exact || !pc.ulc_c_exact || !pc.ulc_ch_exact) {
            hits6++;
            std::cout << "!!! RANK-5 GRAPHIC HIT mask=" << mask << std::endl;
        }
    }
    assert(cnt6 == 112 && hits6 == 0);
    if (!dump_high_rank) {
        std::cout << "ALL connected rank-5 graphic matroids (n=6): " << cnt6
                  << " tested (EXACT __int128 quartic RR + ULC), hits=" << hits6
                  << " min_ulc(chain)=" << min_ulc_c6 << " min_ulc(Chow)=" << min_ulc_ch6 << std::endl;
    }

    std::mt19937_64 rng(12345);
    for (int nv : {7, 8, 9}) {
        std::vector<std::pair<int, int>> all_e;
        for (int i = 0; i < nv; ++i)
            for (int j = i + 1; j < nv; ++j)
                all_e.push_back({i, j});
        int tested = 0, chow_tested = 0, hits = 0;
        double min_ulc_c = 1e9, min_ulc_ch = 1e9;
        int trials = (nv == 7) ? 1500 : (nv == 8 ? 600 : 150);
        for (int t = 0; t < trials; ++t) {
            std::vector<std::pair<int, int>> ed;
            double p = 0.25 + 0.65 * ((t % 10) / 9.0);
            for (auto& e : all_e) if (std::uniform_real_distribution<>(0, 1)(rng) < p) ed.push_back(e);
            if (!is_connected(nv, ed)) continue;
            auto gf = build_graphic_flats(nv, ed);
            int total_f = 0;
            for (auto& l : gf.fbr) total_f += (int)l.size();
            if (total_f > 3500) continue;
            bool do_ch = (total_f <= 1200);
            auto pc = eval_graphic_lattice(nv, gf, do_ch);
            tested++;
            if (do_ch) chow_tested++;
            min_ulc_c = std::min(min_ulc_c, pc.min_ulc_c);
            if (do_ch) min_ulc_ch = std::min(min_ulc_ch, pc.min_ulc_ch);
            if (!pc.ulc_c_exact || !pc.ulc_ch_exact) {
                hits++;
                std::cout << "!!! RANK-" << (nv - 1) << " GRAPHIC ULC HIT" << std::endl;
            }
            if (dump_high_rank) {
                std::cout << "POLY C " << (nv - 1);
                for (auto x : pc.c_bar) std::cout << " " << to_str(x);
                std::cout << "\n";
                if (do_ch) {
                    std::cout << "POLY H " << (nv - 1);
                    for (auto x : pc.chow) std::cout << " " << to_str(x);
                    std::cout << "\n";
                }
            }
        }
        assert(hits == 0);
        if (!dump_high_rank) {
            std::cout << "Rank-" << (nv - 1) << " graphic (n=" << nv << ", 64-bit partition codes): tested="
                      << tested << " (Chow=" << chow_tested << ") hits=" << hits
                      << " min_ulc(chain)=" << min_ulc_c << " min_ulc(Chow)=" << min_ulc_ch << std::endl;
        }
    }
    return 0;
}
