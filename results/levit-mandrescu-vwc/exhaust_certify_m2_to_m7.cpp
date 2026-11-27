#include <iostream>
#include <vector>
#include <cstdint>
#include <set>
#include <unordered_set>
#include <algorithm>
#include <numeric>
#include <thread>
#include <atomic>
#include <mutex>
#include <cstdlib>

using namespace std;

static void require_check(bool cond, const char *expr, int line) {
    if (!cond) {
        std::cerr << "FATAL VERIFICATION FAILURE at line " << line << ": " << expr << "\n";
        std::exit(1);
    }
}
#define REQUIRE_CHECK(cond) require_check((cond), #cond, __LINE__)

// Exhaustive Certification of STRICT Log-Concavity and Unimodality for ALL
// Very Well-Covered (VWC) Graphs with alpha(G) = m in {2, 3, 4, 5, 6, 7}
// (i.e. |V(G)| = 2m <= 14 vertices), using 100% exact integer / __int128 arithmetic
// (zero floating-point comparisons).

uint64_t COMB[16][16];
void init_comb() {
    for (int n = 0; n < 16; ++n) {
        COMB[n][0] = 1;
        for (int k = 1; k <= n; ++k) COMB[n][k] = COMB[n - 1][k - 1] + COMB[n - 1][k];
    }
}

uint64_t canonical_graph(int n, const vector<uint8_t> &adj) {
    vector<int> p(n);
    iota(p.begin(), p.end(), 0);
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        int bit = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (adj[p[i]] & (1u << p[j])) code |= (1ULL << bit);
                bit++;
            }
        if (code < best) best = code;
    } while (next_permutation(p.begin(), p.end()));
    return best;
}

uint64_t canonical_digraph(int m, const vector<uint8_t> &adj) {
    vector<pair<int, int>> sig(m);
    for (int i = 0; i < m; ++i) {
        int od = __builtin_popcount(adj[i]);
        int id = 0;
        for (int j = 0; j < m; ++j) if (adj[j] & (1u << i)) id++;
        sig[i] = {od, id};
    }
    vector<int> verts(m);
    iota(verts.begin(), verts.end(), 0);
    sort(verts.begin(), verts.end(), [&](int a, int b) { return sig[a] < sig[b]; });
    vector<pair<int, int>> blocks;
    for (int i = 0; i < m;) {
        int j = i;
        while (j < m && sig[verts[j]] == sig[verts[i]]) j++;
        blocks.push_back({i, j});
        i = j;
    }
    uint64_t best = ~0ULL;
    auto rec = [&](auto &self, int bidx) -> void {
        if (bidx == (int)blocks.size()) {
            uint64_t code = 0;
            int bit = 0;
            for (int i = 0; i < m; ++i) {
                uint8_t row = adj[verts[i]];
                for (int j = 0; j < m; ++j) {
                    if (row & (1u << verts[j])) code |= (1ULL << bit);
                    bit++;
                }
            }
            if (code < best) best = code;
            return;
        }
        auto [l, r] = blocks[bidx];
        sort(verts.begin() + l, verts.begin() + r);
        do {
            self(self, bidx + 1);
        } while (next_permutation(verts.begin() + l, verts.begin() + r));
    };
    rec(rec, 0);
    return best;
}

vector<vector<uint8_t>> generate_unlabeled_preorders(int m) {
    unordered_set<uint64_t> seen;
    vector<vector<uint8_t>> result;
    for (int k = 1; k <= m; ++k) {
        vector<vector<uint8_t>> posets;
        unordered_set<uint64_t> seen_poset;
        vector<uint8_t> dag(k, 0);
        auto gen_poset = [&](auto &self, int a) -> void {
            if (a < 0) {
                uint64_t c = canonical_digraph(k, dag);
                if (seen_poset.insert(c).second) posets.push_back(dag);
                return;
            }
            int rem = k - 1 - a;
            for (uint32_t sub = 0; sub < (1u << rem); ++sub) {
                uint8_t S = (uint8_t)(sub << (a + 1));
                bool ok = true;
                uint8_t t = S;
                while (t) {
                    int b = __builtin_ctz(t);
                    if ((dag[b] & S) != dag[b]) { ok = false; break; }
                    t &= t - 1;
                }
                if (ok) { dag[a] = S; self(self, a - 1); }
            }
            dag[a] = 0;
        };
        gen_poset(gen_poset, k - 1);

        vector<vector<int>> comps;
        vector<int> cur(k);
        auto gen_comp = [&](auto &self, int idx, int rem) -> void {
            if (idx == k - 1) { cur[idx] = rem; comps.push_back(cur); return; }
            for (int v = 1; v <= rem - (k - 1 - idx); ++v) {
                cur[idx] = v;
                self(self, idx + 1, rem - v);
            }
        };
        gen_comp(gen_comp, 0, m);

        for (auto &d : posets) {
            for (auto &w : comps) {
                vector<int> cls(m);
                int pos = 0;
                for (int a = 0; a < k; ++a) for (int t = 0; t < w[a]; ++t) cls[pos++] = a;
                vector<uint8_t> D(m, 0);
                for (int i = 0; i < m; ++i)
                    for (int j = 0; j < m; ++j)
                        if (i != j && (cls[i] == cls[j] || (d[cls[i]] & (1u << cls[j]))))
                            D[i] |= (1u << j);
                uint64_t code = canonical_digraph(m, D);
                if (seen.insert(code).second) result.push_back(D);
            }
        }
    }
    return result;
}

void bruteforce_crosscheck_small(int m) {
    int n = 2 * m;
    int E = n * (n - 1) / 2;
    vector<pair<int, int>> edges;
    for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) edges.push_back({i, j});
    set<uint64_t> bf_iso;
    set<vector<uint64_t>> bf_polys;
    for (uint32_t mask = 0; mask < (1u << E); ++mask) {
        vector<uint8_t> adj(n, 0);
        for (int e = 0; e < E; ++e) if (mask & (1u << e)) {
            adj[edges[e].first] |= (1u << edges[e].second);
            adj[edges[e].second] |= (1u << edges[e].first);
        }
        bool isol = false;
        for (int u = 0; u < n; ++u) if (!adj[u]) isol = true;
        if (isol) continue;
        vector<uint64_t> poly(m + 1, 0);
        bool ok = true;
        uint32_t all = (1u << n) - 1;
        for (uint32_t S = 0; S < (1u << n); ++S) {
            uint32_t t = S, nb = 0; bool ind = true;
            while (t) {
                int u = __builtin_ctz(t);
                if (adj[u] & S) { ind = false; break; }
                nb |= adj[u];
                t &= t - 1;
            }
            if (!ind) continue;
            int sz = __builtin_popcount(S);
            if ((S | nb) == all && sz != m) { ok = false; break; }
            if (sz <= m) poly[sz]++;
        }
        if (ok) {
            bf_iso.insert(canonical_graph(n, adj));
            bf_polys.insert(poly);
        }
    }

    auto preorders = generate_unlabeled_preorders(m);
    set<uint64_t> dh_iso;
    set<vector<uint64_t>> dh_polys;
    for (auto &D : preorders) {
        vector<uint8_t> up(m, 0), revD(m, 0);
        for (int i = 0; i < m; ++i) {
            up[i] = D[i] | (1u << i); revD[i] = (1u << i);
            for (int j = 0; j < m; ++j) if (D[j] & (1u << i)) revD[i] |= (1u << j);
        }
        vector<pair<int, int>> ce;
        for (int i = 0; i < m; ++i) for (int j = i + 1; j < m; ++j) {
            bool ok = true;
            for (int a = 0; a < m && ok; ++a) if (up[i] & (1u << a))
                for (int b = 0; b < m && ok; ++b) if (up[j] & (1u << b))
                    if (a == b || (D[a] & (1u << b)) || (D[b] & (1u << a))) ok = false;
            if (ok) ce.push_back({i, j});
        }
        int C = ce.size();
        vector<uint32_t> imp(C, 0);
        for (int e1 = 0; e1 < C; ++e1) for (int e2 = 0; e2 < C; ++e2) {
            auto [i, j] = ce[e1]; auto [a, b] = ce[e2];
            if (((up[i] & (1u << a)) && (up[j] & (1u << b))) || ((up[i] & (1u << b)) && (up[j] & (1u << a))))
                imp[e1] |= (1u << e2);
        }
        auto eh = [&](auto &self, int idx, uint32_t chosen, uint32_t forb) -> void {
            if (idx == C) {
                vector<uint8_t> adj(n, 0), H(m, 0);
                for (int i = 0; i < m; ++i) { adj[i] |= (1u << (m + i)); adj[m + i] |= (1u << i); }
                for (int i = 0; i < m; ++i) for (int j = 0; j < m; ++j)
                    if (i != j && (D[i] & (1u << j))) { adj[m + i] |= (1u << j); adj[j] |= (1u << (m + i)); }
                for (int e = 0; e < C; ++e) if (chosen & (1u << e)) {
                    int u = ce[e].first, v = ce[e].second;
                    H[u] |= (1u << v); H[v] |= (1u << u);
                    adj[u] |= (1u << v); adj[v] |= (1u << u);
                }
                dh_iso.insert(canonical_graph(n, adj));
                vector<uint64_t> poly(m + 1, 0);
                for (uint32_t S = 0; S < (1u << m); ++S) {
                    uint32_t t = S; uint8_t down = 0; bool ind = true;
                    while (t) { int u = __builtin_ctz(t); if (H[u] & S) { ind = false; break; } down |= revD[u]; t &= t - 1; }
                    if (!ind) continue;
                    int sz = __builtin_popcount(S), fy = m - __builtin_popcount(down);
                    for (int k = 0; k <= fy; ++k) poly[sz + k] += COMB[fy][k];
                }
                dh_polys.insert(poly);
                return;
            }
            if ((chosen & (1u << idx)) || (forb & (1u << idx))) { self(self, idx + 1, chosen, forb); return; }
            uint32_t nf = forb | (1u << idx);
            for (int e = idx + 1; e < C; ++e) if (imp[e] & (1u << idx)) nf |= (1u << e);
            self(self, idx + 1, chosen, nf);
            if (!(imp[idx] & forb)) self(self, idx + 1, chosen | imp[idx], forb);
        };
        eh(eh, 0, 0, 0);
    }
    REQUIRE_CHECK(bf_iso == dh_iso);
    REQUIRE_CHECK(bf_polys == dh_polys);
    cout << "[CROSS-CHECK m=" << m << " (n=" << n << ")] BF VWC iso classes=" << bf_iso.size()
         << " == (D,H) iso classes=" << dh_iso.size()
         << ", distinct I(G;x)=" << bf_polys.size() << " (EXACT MATCH)\n";
}

void certify_m(int m) {
    const size_t expected_preorders[8] = {0, 1, 3, 9, 33, 139, 718, 4535};
    auto preorders = generate_unlabeled_preorders(m);
    REQUIRE_CHECK(preorders.size() == expected_preorders[m]);

    int Smax = 1 << m;
    vector<uint8_t> POP(Smax);
    for (int i = 0; i < Smax; ++i) POP[i] = __builtin_popcount(i);

    atomic<size_t> next_idx{0};
    atomic<uint64_t> total_DH{0}, strict_lc_fails{0}, uni_fails{0};
    mutex mtx;
    uint64_t global_min_num = 0, global_min_den = 0; // den == 0 means unset
    vector<uint64_t> global_min_poly;

    int nthreads = min((int)thread::hardware_concurrency(), 16);
    if (nthreads < 1) nthreads = 1;
    vector<thread> threads;
    for (int tid = 0; tid < nthreads; ++tid) {
        threads.emplace_back([&]() {
            uint64_t local_DH = 0, local_strict_lc = 0, local_uni = 0;
            uint64_t local_min_num = 0, local_min_den = 0;
            vector<uint64_t> local_min_poly;
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= preorders.size()) break;
                const auto &D = preorders[idx];
                uint8_t up[8], revD[8];
                for (int i = 0; i < m; ++i) {
                    up[i] = D[i] | (1u << i);
                    revD[i] = (1u << i);
                    for (int j = 0; j < m; ++j) if (D[j] & (1u << i)) revD[i] |= (1u << j);
                }
                uint8_t down_mask[128] = {0}, down_pop[128] = {0};
                for (int S = 1; S < Smax; ++S) {
                    int b = __builtin_ctz(S);
                    down_mask[S] = down_mask[S & (S - 1)] | revD[b];
                    down_pop[S] = POP[down_mask[S]];
                }
                vector<pair<int, int>> ce;
                for (int i = 0; i < m; ++i) for (int j = i + 1; j < m; ++j) {
                    bool ok = true;
                    for (int a = 0; a < m && ok; ++a) if (up[i] & (1u << a))
                        for (int b = 0; b < m && ok; ++b) if (up[j] & (1u << b))
                            if (a == b || (D[a] & (1u << b)) || (D[b] & (1u << a))) ok = false;
                    if (ok) ce.push_back({i, j});
                }
                int C = ce.size();
                vector<uint32_t> imp(C, 0);
                for (int e1 = 0; e1 < C; ++e1) for (int e2 = 0; e2 < C; ++e2) {
                    auto [i, j] = ce[e1]; auto [a, b] = ce[e2];
                    if (((up[i] & (1u << a)) && (up[j] & (1u << b))) || ((up[i] & (1u << b)) && (up[j] & (1u << a))))
                        imp[e1] |= (1u << e2);
                }
                uint64_t kill_lo[21] = {0}, kill_hi[21] = {0};
                for (int e = 0; e < C; ++e) {
                    uint8_t em = (1u << ce[e].first) | (1u << ce[e].second);
                    for (int S = 0; S < min(64, Smax); ++S) if ((S & em) == em) kill_lo[e] |= (1ULL << S);
                    for (int S = 64; S < Smax; ++S) if ((S & em) == em) kill_hi[e] |= (1ULL << (S - 64));
                }
                uint64_t init_lo = (Smax >= 64) ? ~0ULL : ((1ULL << Smax) - 1ULL);
                uint64_t init_hi = (Smax > 64) ? ~0ULL : 0ULL;

                auto eh = [&](auto &self, int eidx, uint32_t chosen, uint32_t forb, uint64_t alo, uint64_t ahi) -> void {
                    if (eidx == C) {
                        local_DH++;
                        uint64_t poly[8] = {0};
                        uint64_t t = alo;
                        while (t) {
                            int S = __builtin_ctzll(t);
                            int sz = POP[S], fy = m - down_pop[S];
                            for (int k = 0; k <= fy; ++k) poly[sz + k] += COMB[fy][k];
                            t &= t - 1;
                        }
                        t = ahi;
                        while (t) {
                            int S = 64 + __builtin_ctzll(t);
                            int sz = POP[S], fy = m - down_pop[S];
                            for (int k = 0; k <= fy; ++k) poly[sz + k] += COMB[fy][k];
                            t &= t - 1;
                        }
                        bool strict_lc_ok = true;
                        for (int k = 1; k < m; ++k) {
                            uint64_t num = poly[k] * poly[k];
                            uint64_t den = poly[k - 1] * poly[k + 1];
                            if (den == 0 || num <= den) strict_lc_ok = false;
                            if (den > 0 && (local_min_den == 0 ||
                                (__int128)num * (__int128)local_min_den < (__int128)local_min_num * (__int128)den)) {
                                local_min_num = num;
                                local_min_den = den;
                                local_min_poly.assign(poly, poly + m + 1);
                            }
                        }
                        if (!strict_lc_ok) local_strict_lc++;
                        bool ds = false, uo = true;
                        for (int k = 1; k <= m; ++k) {
                            if (poly[k] < poly[k - 1]) ds = true;
                            else if (poly[k] > poly[k - 1] && ds) uo = false;
                        }
                        if (!uo) local_uni++;
                        return;
                    }
                    if ((chosen & (1u << eidx)) || (forb & (1u << eidx))) {
                        self(self, eidx + 1, chosen, forb, alo, ahi);
                        return;
                    }
                    uint32_t nf = forb | (1u << eidx);
                    for (int e = eidx + 1; e < C; ++e) if (imp[e] & (1u << eidx)) nf |= (1u << e);
                    self(self, eidx + 1, chosen, nf, alo, ahi);
                    if (!(imp[eidx] & forb)) {
                        uint32_t newly = imp[eidx] & ~chosen;
                        uint64_t nlo = alo, nhi = ahi;
                        while (newly) {
                            int e = __builtin_ctz(newly);
                            nlo &= ~kill_lo[e];
                            nhi &= ~kill_hi[e];
                            newly &= newly - 1;
                        }
                        self(self, eidx + 1, chosen | imp[eidx], forb, nlo, nhi);
                    }
                };
                eh(eh, 0, 0, 0, init_lo, init_hi);
            }
            total_DH += local_DH;
            strict_lc_fails += local_strict_lc;
            uni_fails += local_uni;
            lock_guard<mutex> lk(mtx);
            if (local_min_den > 0 && (global_min_den == 0 ||
                (__int128)local_min_num * (__int128)global_min_den < (__int128)global_min_num * (__int128)local_min_den)) {
                global_min_num = local_min_num;
                global_min_den = local_min_den;
                global_min_poly = local_min_poly;
            }
        });
    }
    for (auto &t : threads) t.join();

    REQUIRE_CHECK(global_min_den > 0);
    uint64_t g = std::gcd(global_min_num, global_min_den);
    uint64_t red_num = global_min_num / g;
    uint64_t red_den = global_min_den / g;

    uint64_t exp_num = (uint64_t)(m / 2 + 1) * ((m + 1) / 2 + 1);
    uint64_t exp_den = (uint64_t)(m / 2) * ((m + 1) / 2);
    uint64_t eg = std::gcd(exp_num, exp_den);
    exp_num /= eg;
    exp_den /= eg;

    cout << "[CERTIFIED m=" << m << " (n=" << 2 * m << ")] unlabeled_preorders=" << preorders.size()
         << " (OEIS A001930=" << expected_preorders[m] << ")"
         << ", total_(D,H)=" << total_DH.load()
         << ", STRICT_LC_FAILS=" << strict_lc_fails.load()
         << ", UNI_FAILS=" << uni_fails.load()
         << ", exact_min_LC_ratio=" << red_num << "/" << red_den << " (extremal I=[";
    for (size_t i = 0; i < global_min_poly.size(); ++i) cout << (i ? "," : "") << global_min_poly[i];
    cout << "])\n";
    REQUIRE_CHECK(strict_lc_fails.load() == 0 && uni_fails.load() == 0);
    REQUIRE_CHECK(red_num == exp_num && red_den == exp_den);
}

int main() {
    init_comb();
    bruteforce_crosscheck_small(2);
    bruteforce_crosscheck_small(3);
    for (int m = 2; m <= 7; ++m) certify_m(m);
    cout << "ALL EXHAUSTIVE CERTIFICATIONS (m=2..7, n<=14) PASSED WITH ZERO STRICT-LC/UNI FAILURES (EXACT __int128)!\n";
    return 0;
}
