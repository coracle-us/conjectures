// Exact integer (__int128) C++20 certification over graphic, binary, and ternary matroids
// for real-rootedness (exact cubic/quartic discriminants in __int128) and exact ULC/unimodality
// of proper chain polynomials c_{\bar{L}}(t). ZERO floating-point reliance for any certification.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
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
    while (x > 0) {
        s.push_back('0' + int(x % 10));
        x /= 10;
    }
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
    if (d == 2) {
        assert(c[1] < (i128)100000000000000000LL);
        return c[1] * c[1] >= 4 * c[0] * c[2];
    }
    if (d == 3) {
        i128 a = c[3], b = c[2], cc = c[1], dd = c[0];
        i128 mx = std::max({a, b, cc, dd});
        assert(mx <= (i128)300000000LL);
        i128 disc = b * b * cc * cc
                  - 4 * a * cc * cc * cc
                  - 4 * b * b * b * dd
                  - 27 * a * a * dd * dd
                  + 18 * a * b * cc * dd;
        return disc >= 0;
    }
    if (d == 4) {
        i128 a = c[4], b = c[3], cc = c[2], dd = c[1], ee = c[0];
        i128 mx = std::max({a, b, cc, dd, ee});
        assert(mx <= (i128)300000LL);
        i128 P = 8 * a * cc - 3 * b * b;
        i128 D = 64 * a * a * a * ee - 16 * a * a * cc * cc + 16 * a * b * b * cc
               - 16 * a * a * b * dd - 3 * b * b * b * b;
        i128 I = 12 * a * ee - 3 * b * dd + cc * cc;
        i128 J = 72 * a * cc * ee + 9 * b * cc * dd - 27 * a * dd * dd - 27 * ee * b * b - 2 * cc * cc * cc;
        i128 disc27 = 4 * I * I * I - J * J;
        return (disc27 > 0 && P < 0 && D < 0);
    }
    assert(false && "Exact deg<=4 checker called with deg > 4!");
    return false;
}

struct ChainResult {
    int rank;
    int num_flats;
    std::vector<i128> c;
    double min_lc_ratio;
    double min_ulc_ratio;
    bool ulc_exact;
    bool unimodal_proper;
    bool unimodal_full;
};

ChainResult compute_chain_poly(const std::vector<std::vector<u64>>& fbr) {
    int r = (int)fbr.size() - 1;
    ChainResult res;
    res.rank = r;
    res.num_flats = 0;
    for (auto& layer : fbr) res.num_flats += (int)layer.size();
    res.c.assign(std::max(1, r), 0);
    res.c[0] = 1;
    if (r <= 1) {
        res.min_lc_ratio = 1e9;
        res.min_ulc_ratio = 1e9;
        res.ulc_exact = true;
        res.unimodal_proper = res.unimodal_full = true;
        return res;
    }

    std::vector<std::vector<std::array<i128, 12>>> dp(r);
    for (int rk = 1; rk < r; ++rk) {
        int m = (int)fbr[rk].size();
        dp[rk].resize(m);
        for (int i = 0; i < m; ++i) {
            u64 f = fbr[rk][i];
            auto& vec = dp[rk][i];
            vec.fill(0);
            vec[1] = 1;
            for (int srk = 1; srk < rk; ++srk) {
                const auto& sub_layer = fbr[srk];
                const auto& sub_dp = dp[srk];
                int sm = (int)sub_layer.size();
                for (int j = 0; j < sm; ++j) {
                    u64 g = sub_layer[j];
                    if ((g & f) == g) {
                        for (int k = 1; k <= srk; ++k) {
                            vec[k + 1] += sub_dp[j][k];
                        }
                    }
                }
            }
            for (int k = 1; k <= rk; ++k) res.c[k] += vec[k];
        }
    }

    res.ulc_exact = is_ulc_exact(res.c);
    int d = r - 1;
    res.min_lc_ratio = 1e9;
    res.min_ulc_ratio = 1e9;
    for (int k = 1; k < d; ++k) {
        long double lc = (to_ld(res.c[k]) * to_ld(res.c[k])) / (to_ld(res.c[k - 1]) * to_ld(res.c[k + 1]));
        if (lc < res.min_lc_ratio) res.min_lc_ratio = (double)lc;
        long double ulc = lc * (long double)(binom(d, k - 1) * binom(d, k + 1)) /
                          (long double)(binom(d, k) * binom(d, k));
        if (ulc < res.min_ulc_ratio) res.min_ulc_ratio = (double)ulc;
    }
    auto check_uni = [](const std::vector<i128>& v) {
        bool dec = false;
        for (size_t i = 1; i < v.size(); ++i) {
            if (v[i] < v[i - 1]) dec = true;
            else if (v[i] > v[i - 1] && dec) return false;
        }
        return true;
    };
    res.unimodal_proper = check_uni(res.c);
    std::vector<i128> cf(r + 2, 0);
    for (int i = 0; i < r; ++i) {
        cf[i] += res.c[i];
        cf[i + 1] += 2 * res.c[i];
        cf[i + 2] += res.c[i];
    }
    res.unimodal_full = check_uni(cf);
    return res;
}

std::vector<std::vector<u64>> flats_from_graph(int nv, const std::vector<std::pair<int, int>>& edges, int max_flats = 4000) {
    int m = (int)edges.size();
    auto closure = [&](u64 mask) -> u64 {
        int par[16];
        for (int i = 0; i < nv; ++i) par[i] = i;
        auto find = [&](int x) {
            while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
            return x;
        };
        u64 tmp = mask;
        while (tmp) {
            int i = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int a = find(edges[i].first), b = find(edges[i].second);
            if (a != b) par[a] = b;
        }
        u64 res = 0;
        for (int i = 0; i < m; ++i) {
            if (find(edges[i].first) == find(edges[i].second)) res |= (1ULL << i);
        }
        return res;
    };
    std::vector<std::vector<u64>> fbr;
    fbr.push_back({0ULL});
    std::unordered_map<u64, int> seen;
    seen[0ULL] = 0;
    int total = 1;
    while (true) {
        std::vector<u64> nxt;
        for (u64 f : fbr.back()) {
            u64 rem = (((1ULL << m) - 1) ^ f);
            while (rem) {
                int e = __builtin_ctzll(rem);
                rem &= rem - 1;
                u64 g = closure(f | (1ULL << e));
                if (!seen.count(g)) {
                    seen[g] = (int)fbr.size();
                    nxt.push_back(g);
                    if (++total > max_flats) return {};
                }
            }
        }
        if (nxt.empty()) break;
        fbr.push_back(std::move(nxt));
    }
    return fbr;
}

std::vector<std::vector<u64>> flats_from_binary(const std::vector<u32>& cols, int max_flats = 4000) {
    int n = (int)cols.size();
    auto closure = [&](u64 mask) -> u64 {
        u32 basis[10];
        int bsz = 0;
        u64 tmp = mask;
        while (tmp) {
            int i = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            u32 v = cols[i];
            for (int j = 0; j < bsz; ++j) {
                if ((v ^ basis[j]) < v) v ^= basis[j];
            }
            if (v) {
                basis[bsz++] = v;
                for (int j = bsz - 1; j > 0 && basis[j] > basis[j - 1]; --j)
                    std::swap(basis[j], basis[j - 1]);
            }
        }
        u64 res = 0;
        for (int i = 0; i < n; ++i) {
            u32 v = cols[i];
            for (int j = 0; j < bsz; ++j) {
                if ((v ^ basis[j]) < v) v ^= basis[j];
            }
            if (v == 0) res |= (1ULL << i);
        }
        return res;
    };
    std::vector<std::vector<u64>> fbr;
    fbr.push_back({0ULL});
    std::unordered_map<u64, int> seen;
    seen[0ULL] = 0;
    int total = 1;
    while (true) {
        std::vector<u64> nxt;
        for (u64 f : fbr.back()) {
            u64 rem = (((1ULL << n) - 1) ^ f);
            while (rem) {
                int e = __builtin_ctzll(rem);
                rem &= rem - 1;
                u64 g = closure(f | (1ULL << e));
                if (!seen.count(g)) {
                    seen[g] = (int)fbr.size();
                    nxt.push_back(g);
                    if (++total > max_flats) return {};
                }
            }
        }
        if (nxt.empty()) break;
        fbr.push_back(std::move(nxt));
    }
    return fbr;
}

std::vector<std::vector<u64>> flats_from_f3(const std::vector<std::array<int, 5>>& cols, int dim, int max_flats = 4000) {
    int n = (int)cols.size();
    auto closure = [&](u64 mask) -> u64 {
        int piv[5];
        int basis[5][5];
        int bsz = 0;
        u64 tmp = mask;
        while (tmp) {
            int i = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int v[5];
            for (int k = 0; k < dim; ++k) v[k] = cols[i][k];
            for (int j = 0; j < bsz; ++j) {
                int f = v[piv[j]];
                if (f) {
                    for (int k = piv[j]; k < dim; ++k) {
                        v[k] = (v[k] - f * basis[j][k]) % 3;
                        if (v[k] < 0) v[k] += 3;
                    }
                }
            }
            int p = -1;
            for (int k = 0; k < dim; ++k) if (v[k]) { p = k; break; }
            if (p != -1) {
                int inv = (v[p] == 1) ? 1 : 2;
                for (int k = p; k < dim; ++k) basis[bsz][k] = (v[k] * inv) % 3;
                for (int k = 0; k < p; ++k) basis[bsz][k] = 0;
                piv[bsz++] = p;
            }
        }
        u64 res = 0;
        for (int i = 0; i < n; ++i) {
            int v[5];
            for (int k = 0; k < dim; ++k) v[k] = cols[i][k];
            for (int j = 0; j < bsz; ++j) {
                int f = v[piv[j]];
                if (f) {
                    for (int k = piv[j]; k < dim; ++k) {
                        v[k] = (v[k] - f * basis[j][k]) % 3;
                        if (v[k] < 0) v[k] += 3;
                    }
                }
            }
            bool z = true;
            for (int k = 0; k < dim; ++k) if (v[k]) { z = false; break; }
            if (z) res |= (1ULL << i);
        }
        return res;
    };
    std::vector<std::vector<u64>> fbr;
    fbr.push_back({0ULL});
    std::unordered_map<u64, int> seen;
    seen[0ULL] = 0;
    int total = 1;
    while (true) {
        std::vector<u64> nxt;
        for (u64 f : fbr.back()) {
            u64 rem = (((1ULL << n) - 1) ^ f);
            while (rem) {
                int e = __builtin_ctzll(rem);
                rem &= rem - 1;
                u64 g = closure(f | (1ULL << e));
                if (!seen.count(g)) {
                    seen[g] = (int)fbr.size();
                    nxt.push_back(g);
                    if (++total > max_flats) return {};
                }
            }
        }
        if (nxt.empty()) break;
        fbr.push_back(std::move(nxt));
    }
    return fbr;
}

int main() {
    std::mt19937_64 rng(42);

    std::cout << "=== 1. EXHAUSTIVE EXACT __int128 CERTIFICATION: ALL n=5 GRAPHS (2^10 = 1024) ===" << std::endl;
    std::vector<std::pair<int, int>> e5;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            e5.push_back({i, j});
    int n5_all = 0, n5_rk4 = 0, n5_hits = 0;
    double best_n5_ulc = 1e9;
    for (int mask = 0; mask < (1 << 10); ++mask) {
        std::vector<std::pair<int, int>> ed;
        for (int i = 0; i < 10; ++i) if (mask & (1 << i)) ed.push_back(e5[i]);
        auto fbr = flats_from_graph(5, ed, 1000);
        auto cr = compute_chain_poly(fbr);
        n5_all++;
        if (cr.rank == 4) n5_rk4++;
        bool rr = is_real_rooted_exact_deg4(cr.c);
        if (cr.rank == 4 && cr.min_ulc_ratio < best_n5_ulc) best_n5_ulc = cr.min_ulc_ratio;
        if (!rr || !cr.ulc_exact || !cr.unimodal_proper) {
            n5_hits++;
            std::cout << "!!! n=5 GRAPHIC HIT mask=" << mask << " rk=" << cr.rank << std::endl;
        }
    }
    assert(n5_all == 1024 && n5_rk4 == 728 && n5_hits == 0);
    std::cout << "n=5 ALL graphs: total=" << n5_all << " connected(rk=4)=" << n5_rk4
              << " hits=" << n5_hits << " min_ulc(rk=4)=" << std::setprecision(6) << best_n5_ulc << std::endl;

    std::cout << "\n=== 2. EXHAUSTIVE EXACT __int128 CERTIFICATION: ALL RANK-4 BINARY IN PG(3,2) ===" << std::endl;
    double best_b_ulc = 1e9, best_b_lc = 1e9;
    std::vector<i128> best_b_c;
    int b_tested = 0, b_sz4 = 0, b_hits = 0;
    for (u32 mask = 0; mask < (1U << 15); ++mask) {
        int pc = __builtin_popcount(mask);
        if (pc < 4) continue;
        std::vector<u32> cols;
        for (int i = 0; i < 15; ++i) if (mask & (1U << i)) cols.push_back(i + 1);
        auto fbr = flats_from_binary(cols, 1000);
        if (fbr.empty() || (int)fbr.size() - 1 != 4) continue;
        auto cr = compute_chain_poly(fbr);
        b_tested++;
        if (pc == 4) b_sz4++;
        bool rr = is_real_rooted_exact_deg4(cr.c);
        if (cr.min_ulc_ratio < best_b_ulc) { best_b_ulc = cr.min_ulc_ratio; best_b_c = cr.c; }
        if (cr.min_lc_ratio < best_b_lc) best_b_lc = cr.min_lc_ratio;
        if (!rr || !cr.ulc_exact || !cr.unimodal_proper) {
            b_hits++;
            std::cout << "!!! BINARY PG(3,2) HIT mask=" << mask << std::endl;
        }
    }
    assert(b_sz4 == 840 && b_tested == 31232 && b_hits == 0);
    std::cout << "ALL PG(3,2) rank-4 subsets: tested=" << b_tested << " (incl. " << b_sz4 << " bases B_4)"
              << " hits=" << b_hits << " min_ulc=" << best_b_ulc << " min_lc=" << best_b_lc << " best_c=[";
    for (auto x : best_b_c) std::cout << to_str(x) << " ";
    std::cout << "]" << std::endl;

    std::cout << "\n=== 3. EXACT __int128 CERTIFICATION: RANDOM RANK-5 BINARY IN PG(4,2) ===" << std::endl;
    int b5_tested = 0, b5_hits = 0;
    double best_b5_ulc = 1e9, best_b5_lc = 1e9;
    std::vector<i128> best_b5_c;
    for (int t = 0; t < 3000; ++t) {
        int sz = 7 + (t % 12);
        std::vector<u32> pool(31);
        std::iota(pool.begin(), pool.end(), 1);
        std::shuffle(pool.begin(), pool.end(), rng);
        pool.resize(sz);
        auto fbr = flats_from_binary(pool, 2000);
        if (fbr.empty() || (int)fbr.size() - 1 != 5) continue;
        auto cr = compute_chain_poly(fbr);
        b5_tested++;
        bool rr = is_real_rooted_exact_deg4(cr.c);
        if (cr.min_ulc_ratio < best_b5_ulc) { best_b5_ulc = cr.min_ulc_ratio; best_b5_c = cr.c; }
        if (cr.min_lc_ratio < best_b5_lc) best_b5_lc = cr.min_lc_ratio;
        if (!rr || !cr.ulc_exact || !cr.unimodal_proper) {
            b5_hits++;
            std::cout << "!!! BINARY PG(4,2) HIT" << std::endl;
        }
    }
    assert(b5_hits == 0);
    std::cout << "PG(4,2) rank-5 random tested=" << b5_tested << " hits=" << b5_hits
              << " min_ulc=" << best_b5_ulc << " min_lc=" << best_b5_lc << " best_c=[";
    for (auto x : best_b5_c) std::cout << to_str(x) << " ";
    std::cout << "]" << std::endl;

    std::cout << "\n=== 4. EXACT __int128 CERTIFICATION: RANK-4 TERNARY IN PG(3,3) ===" << std::endl;
    std::vector<std::array<int, 5>> pg33;
    for (int a = 0; a < 3; ++a)
    for (int b = 0; b < 3; ++b)
    for (int c = 0; c < 3; ++c)
    for (int d = 0; d < 3; ++d) {
        int v[4] = {a, b, c, d};
        int first = -1;
        for (int k = 0; k < 4; ++k) if (v[k]) { first = k; break; }
        if (first != -1 && v[first] == 1) pg33.push_back({a, b, c, d, 0});
    }
    int t_tested = 0, t_hits = 0;
    double best_t_ulc = 1e9, best_t_lc = 1e9;
    std::vector<i128> best_t_c;
    for (int t = 0; t < 2500; ++t) {
        std::vector<std::array<int, 5>> sub;
        if (t < 500) {
            for (auto& v : pg33) if (v[3] == 0) sub.push_back(v);
            std::vector<std::array<int, 5>> out;
            for (auto& v : pg33) if (v[3] != 0) out.push_back(v);
            std::shuffle(out.begin(), out.end(), rng);
            int k = 1 + (t % 10);
            for (int i = 0; i < k; ++i) sub.push_back(out[i]);
        } else {
            int sz = 7 + (t % 14);
            auto pool = pg33;
            std::shuffle(pool.begin(), pool.end(), rng);
            sub.assign(pool.begin(), pool.begin() + sz);
        }
        auto fbr = flats_from_f3(sub, 4, 2500);
        if (fbr.empty() || (int)fbr.size() - 1 != 4) continue;
        auto cr = compute_chain_poly(fbr);
        t_tested++;
        bool rr = is_real_rooted_exact_deg4(cr.c);
        if (cr.min_ulc_ratio < best_t_ulc) { best_t_ulc = cr.min_ulc_ratio; best_t_c = cr.c; }
        if (cr.min_lc_ratio < best_t_lc) best_t_lc = cr.min_lc_ratio;
        if (!rr || !cr.ulc_exact || !cr.unimodal_proper) {
            t_hits++;
            std::cout << "!!! TERNARY PG(3,3) HIT" << std::endl;
        }
    }
    assert(t_hits == 0);
    std::cout << "PG(3,3) rank-4 tested=" << t_tested << " hits=" << t_hits
              << " min_ulc=" << best_t_ulc << " min_lc=" << best_t_lc << " best_c=[";
    for (auto x : best_t_c) std::cout << to_str(x) << " ";
    std::cout << "]" << std::endl;

    std::cout << "\nALL EXACT __int128 GRAPHIC/BINARY/TERNARY CERTIFICATIONS PASSED 100%!" << std::endl;
    return 0;
}
