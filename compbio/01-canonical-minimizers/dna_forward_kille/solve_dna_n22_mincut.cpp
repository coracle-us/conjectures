#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <thread>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

i64 binary_bound(int n, int w) {
    std::vector<i64> prim(n + 1, 0);
    i64 res = 0;
    for (int p = 1; p <= n; ++p) {
        if (n % p == 0) {
            i64 s = (1LL << p);
            for (int d = 1; d < p; ++d) {
                if (p % d == 0) s -= prim[d];
            }
            prim[p] = s;
            res += (s / p) * ((p + w - 1) / w);
        }
    }
    return res;
}

struct Dinic {
    struct Edge {
        int to;
        int rev;
        int cap;
    };
    int V;
    std::vector<std::vector<Edge>> adj;
    std::vector<int> level, ptr;

    explicit Dinic(int v) : V(v), adj(v), level(v), ptr(v) {}

    void add_dir_edge(int u, int v, int cap) {
        Edge a{v, static_cast<int>(adj[v].size()), cap};
        Edge b{u, static_cast<int>(adj[u].size()), 0};
        adj[u].push_back(a);
        adj[v].push_back(b);
    }

    void add_undir_edge(int u, int v, int cap) {
        Edge a{v, static_cast<int>(adj[v].size()), cap};
        Edge b{u, static_cast<int>(adj[u].size()), cap};
        adj[u].push_back(a);
        adj[v].push_back(b);
    }

    bool bfs(int s, int t) {
        std::fill(level.begin(), level.end(), -1);
        level[s] = 0;
        std::queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (const auto& e : adj[u]) {
                if (e.cap > 0 && level[e.to] == -1) {
                    level[e.to] = level[u] + 1;
                    if (e.to == t) return true;
                    q.push(e.to);
                }
            }
        }
        return level[t] != -1;
    }

    int dfs(int u, int t, int pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int& cid = ptr[u]; cid < static_cast<int>(adj[u].size()); ++cid) {
            auto& e = adj[u][cid];
            if (e.cap <= 0 || level[e.to] != level[u] + 1) continue;
            int tr = dfs(e.to, t, std::min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr;
            adj[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }

    i64 max_flow(int s, int t) {
        i64 flow = 0;
        while (bfs(s, t)) {
            std::fill(ptr.begin(), ptr.end(), 0);
            while (int pushed = dfs(s, t, 1000000000)) {
                flow += pushed;
            }
        }
        return flow;
    }

    std::vector<uint8_t> source_side(int s) const {
        std::vector<uint8_t> vis(V, 0);
        std::queue<int> q;
        vis[s] = 1;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (const auto& e : adj[u]) {
                if (e.cap > 0 && !vis[e.to]) {
                    vis[e.to] = 1;
                    q.push(e.to);
                }
            }
        }
        return vis;
    }
};

struct MinCutOrbitSolver {
    int n, w, ell;
    u32 N_win, N_edge;
    u32 alt_a, alt_b;
    std::vector<int8_t> pin_val;
    std::vector<uint8_t> is_ignored_win;
    std::vector<uint8_t> mrcoven_pref;

    struct Circle {
        uint8_t period;
        uint8_t req_chg;
        u32 start_idx;
    };

    std::vector<Circle> circles;
    std::vector<u32> flat_edges;
    std::vector<u32> edge_to_circle;

    MinCutOrbitSolver(int n_, int w_)
        : n(n_), w(w_), ell(n_ - 1),
          N_win(1U << (n_ - 1)), N_edge(1U << n_),
          pin_val(1U << (n_ - 1), -1),
          is_ignored_win(1U << (n_ - 1), 0),
          mrcoven_pref(1U << (n_ - 1), 0),
          edge_to_circle(1U << n_, UINT32_MAX)
    {
        assert((n % 2) == 0 && (n % w) == 1);
        alt_a = ((1U << ell) - 1U) / 3U;
        alt_b = 2U * alt_a + 1U;

        is_ignored_win[0] = 1;
        is_ignored_win[alt_a] = 1;
        is_ignored_win[alt_b] = 1;
        is_ignored_win[N_win - 1U] = 1;

        u32 mask_edge = N_edge - 1U;
        int pinned_cnt = 0;
        auto add_forced_pin = [&](u32 cu, int8_t forced) {
            if (pin_val[cu] < 0) {
                pin_val[cu] = forced;
                ++pinned_cnt;
            } else {
                assert(pin_val[cu] == forced);
            }
        };

        if (w == 3) {
            // Exact PR #1353 following-window pins removing the w=3 slack-2 alternating boundary obstruction!
            u32 follow_u = alt_b - 1U;
            is_ignored_win[follow_u] = 1;
            const u32 std_starts[3] = {1U, 2U * alt_b + 1U, 2U * follow_u + 1U};
            for (u32 se : std_starts) {
                u32 cur = se;
                for (int step = 0; step < n; ++step) {
                    if (step > 0) add_forced_pin(cur >> 1, static_cast<int8_t>(2 - ((step - 1) % 3)));
                    cur = ((cur << 1) & mask_edge) | (cur >> (n - 1));
                }
            }
            // On W_0 (start edge 2*alt_a + 0): step 0 = alt_a (ignored), step 1 = follow_u (ignored),
            // steps 2..21 forced to 2, 1, 0, ..., 2, 1 (giving [alt_a>>1] = 1 and [699048] = 2)!
            u32 cur = 2U * alt_a + 0U;
            for (int step = 0; step < n; ++step) {
                if (step >= 2) add_forced_pin(cur >> 1, static_cast<int8_t>(2 - ((step - 2) % 3)));
                cur = ((cur << 1) & mask_edge) | (cur >> (n - 1));
            }
        } else {
            const u32 start_edges[3] = {1U, 2U * alt_a + 0U, 2U * alt_b + 1U};
            for (u32 se : start_edges) {
                u32 cur = se;
                for (int step = 0; step < n; ++step) {
                    if (step > 0) add_forced_pin(cur >> 1, static_cast<int8_t>((w - 1) - ((step - 1) % w)));
                    cur = ((cur << 1) & mask_edge) | (cur >> (n - 1));
                }
            }
        }

        // Exact mrcoven94-2 prior: leftmost minimum binary k-mer with leading bit flipped!
        int k = n - w;
        u32 kmask = (1U << k) - 1U;
        u32 top_kbit = 1U << (k - 1);
        for (u32 u = 0; u < N_win; ++u) {
            if (pin_val[u] >= 0) {
                mrcoven_pref[u] = static_cast<uint8_t>(pin_val[u]);
                continue;
            }
            u32 best_key = UINT32_MAX;
            int best_o = 0;
            for (int o = 0; o < w; ++o) {
                int shift = ell - k - o;
                u32 key = ((u >> shift) & kmask) ^ top_kbit;
                if (key < best_key) {
                    best_key = key;
                    best_o = o;
                }
            }
            mrcoven_pref[u] = static_cast<uint8_t>(best_o);
        }

        flat_edges.reserve(N_edge);
        std::vector<uint8_t> seen(N_edge, 0);
        for (u32 x = 0; x < N_edge; ++x) {
            if (seen[x]) continue;
            u32 cid = static_cast<u32>(circles.size());
            u32 sidx = static_cast<u32>(flat_edges.size());
            u32 cur = x;
            int p = 0;
            while (!seen[cur]) {
                seen[cur] = 1;
                edge_to_circle[cur] = cid;
                flat_edges.push_back(cur);
                ++p;
                cur = ((cur << 1) & mask_edge) | (cur >> (n - 1));
            }
            uint8_t req = static_cast<uint8_t>((p + w - 1) / w);
            circles.push_back({static_cast<uint8_t>(p), req, sidx});
        }
        std::cout << "[MinCutOrbitSolver n=" << n << " w=" << w << "] circles=" << circles.size()
                  << " forced_pins=" << pinned_cnt << " binary_target=" << binary_bound(n, w) << std::endl;
    }

    u32 count_bad(const std::vector<uint8_t>& ev) const {
        u32 bad = 0;
        for (u32 u = 0; u < N_win; ++u) {
            if (is_ignored_win[u]) continue;
            uint8_t v0 = ev[2U * u], v1 = ev[2U * u + 1U];
            if (v0 != v1 || (pin_val[u] >= 0 && v0 != static_cast<uint8_t>(pin_val[u]))) {
                ++bad;
            }
        }
        return bad;
    }

    void run_local_updates(
        std::vector<uint8_t>& edge_val,
        std::vector<uint8_t>& best_edge_val,
        u32& best_bad_out,
        const std::vector<uint8_t>& pref_vec,
        std::vector<float>& wt,
        std::vector<u32>& bad_list,
        std::vector<int32_t>& bad_pos,
        std::mt19937_64& rng,
        int tid,
        u64 iters,
        bool do_init_sweeps,
        std::atomic<bool>* stop_flag = nullptr
    ) const {
        auto is_win_bad = [&](u32 u) -> bool {
            if (is_ignored_win[u]) return false;
            uint8_t v0 = edge_val[2U * u];
            uint8_t v1 = edge_val[2U * u + 1U];
            if (v0 != v1) return true;
            if (pin_val[u] >= 0 && v0 != static_cast<uint8_t>(pin_val[u])) return true;
            return false;
        };

        auto sync_win = [&](u32 u) {
            bool b = is_win_bad(u);
            if (b && bad_pos[u] == -1) {
                bad_pos[u] = static_cast<int32_t>(bad_list.size());
                bad_list.push_back(u);
            } else if (!b && bad_pos[u] != -1) {
                int32_t idx = bad_pos[u];
                u32 last = bad_list.back();
                bad_list[idx] = last;
                bad_pos[last] = idx;
                bad_list.pop_back();
                bad_pos[u] = -1;
            }
        };

        constexpr float NEG_INF = -1e30f;
        float score_tbl[24][8];
        float run_best[24][8];
        uint8_t run_best_off[24][8];
        float dp[10][24];
        uint8_t parent_len[10][24];

        auto resample_circle = [&](u32 cid, bool use_twins, bool track_bad, float noise_amp) {
            const Circle& C = circles[cid];
            int p = C.period;
            int req = C.req_chg;
            const u32* c_edges = &flat_edges[C.start_idx];

            if (p <= 2) {
                for (int i = 0; i < p; ++i) {
                    u32 e = c_edges[i];
                    u32 u = e >> 1;
                    edge_val[e] = (pin_val[u] >= 0) ? static_cast<uint8_t>(pin_val[u]) : static_cast<uint8_t>(i % w);
                    if (track_bad) sync_win(u);
                }
                return;
            }

            for (int i = 0; i < p; ++i) {
                u32 e = c_edges[i];
                u32 u = e >> 1;
                uint8_t twin_v = edge_val[e ^ 1U];
                int8_t pv = pin_val[u];
                uint8_t pref = pref_vec[u];
                float wu = wt[u];

                for (int o = 0; o < w; ++o) {
                    if (pv >= 0 && o != pv) {
                        score_tbl[i][o] = -1e20f;
                    } else {
                        float sc = (o == pref) ? 0.02f : 0.0f;
                        u32 rbits = static_cast<u32>(rng());
                        float r01 = static_cast<float>(rbits & 0xFFFFU) * (1.0f / 65536.0f);
                        if (use_twins && !is_ignored_win[u] && o == twin_v) {
                            sc += wu * (1.0f + noise_amp * (r01 - 0.5f));
                        } else {
                            sc += 0.001f * r01;
                        }
                        score_tbl[i][o] = sc;
                    }
                }
            }

            for (int s = 0; s < p; ++s) {
                for (int len = 1; len <= w; ++len) {
                    float best_sc = NEG_INF;
                    int best_o = len - 1;
                    for (int o = len - 1; o < w; ++o) {
                        float sum = 0.0f;
                        for (int j = 0; j < len; ++j) {
                            int pos = s + j;
                            if (pos >= p) pos -= p;
                            sum += score_tbl[pos][o - j];
                        }
                        if (sum > best_sc) {
                            best_sc = sum;
                            best_o = o;
                        }
                    }
                    run_best[s][len] = best_sc;
                    run_best_off[s][len] = static_cast<uint8_t>(best_o);
                }
            }

            float global_best = NEG_INF;
            int best_s0 = 0;
            uint8_t best_lens[10];

            for (int s0 = 0; s0 < w; ++s0) {
                for (int r = 0; r <= req; ++r)
                    for (int d = 0; d <= p; ++d) dp[r][d] = NEG_INF;
                dp[0][0] = 0.0f;

                for (int r = 0; r < req; ++r) {
                    int min_d = r;
                    int max_d = std::min(p - (req - r), r * w);
                    for (int d = min_d; d <= max_d; ++d) {
                        float cur = dp[r][d];
                        if (cur <= -1e25f) continue;
                        int s = s0 + d;
                        if (s >= p) s -= p;
                        int max_len = std::min(w, p - d - (req - 1 - r));
                        int min_len = std::max(1, p - d - (req - 1 - r) * w);
                        for (int len = min_len; len <= max_len; ++len) {
                            float cand = cur + run_best[s][len];
                            if (cand > dp[r + 1][d + len]) {
                                dp[r + 1][d + len] = cand;
                                parent_len[r + 1][d + len] = static_cast<uint8_t>(len);
                            }
                        }
                    }
                }
                if (dp[req][p] > global_best) {
                    global_best = dp[req][p];
                    best_s0 = s0;
                    int d = p;
                    for (int r = req; r >= 1; --r) {
                        uint8_t l = parent_len[r][d];
                        best_lens[r - 1] = l;
                        d -= l;
                    }
                }
            }

            int d = 0;
            for (int r = 0; r < req; ++r) {
                int len = best_lens[r];
                int s = best_s0 + d;
                if (s >= p) s -= p;
                int o = run_best_off[s][len];
                for (int j = 0; j < len; ++j) {
                    int pos = s + j;
                    if (pos >= p) pos -= p;
                    edge_val[c_edges[pos]] = static_cast<uint8_t>(o - j);
                }
                d += len;
            }
            if (track_bad) {
                for (int i = 0; i < p; ++i) sync_win(c_edges[i] >> 1);
            }
        };

        if (do_init_sweeps) {
            for (u32 cid = 0; cid < circles.size(); ++cid) resample_circle(cid, false, false, 0.05f);
            for (int pass = 0; pass < 5; ++pass) {
                for (u32 cid = 0; cid < circles.size(); ++cid) resample_circle(cid, true, false, 0.01f);
            }
        } else {
            const u32 se[3] = {1U, 2U * alt_a + 0U, 2U * alt_b + 1U};
            for (u32 e : se) resample_circle(edge_to_circle[e], true, false, 0.01f);
        }

        bad_list.clear();
        std::fill(bad_pos.begin(), bad_pos.end(), -1);
        for (u32 u = 0; u < N_win; ++u) sync_win(u);

        if (bad_list.size() < best_bad_out) {
            best_bad_out = static_cast<u32>(bad_list.size());
            best_edge_val = edge_val;
        }

        float bump = 1.0f + 0.25f * static_cast<float>(tid % 4);
        float base_noise = 0.12f + 0.05f * static_cast<float>(tid % 4);

        for (u64 iter = 1; iter <= iters; ++iter) {
            if (bad_list.empty()) {
                best_bad_out = 0;
                best_edge_val = edge_val;
                if (stop_flag) stop_flag->store(true, std::memory_order_relaxed);
                break;
            }
            if ((iter & 1023ULL) == 0ULL && stop_flag && stop_flag->load(std::memory_order_relaxed)) {
                break;
            }
            u32 u = bad_list[rng() % bad_list.size()];
            wt[u] += bump;
            if (wt[u] > 1e6f) {
                for (float& x : wt) x *= 0.125f;
            }
            float step_noise = (bad_list.size() <= 32)
                ? (0.04f + 0.02f * static_cast<float>(tid % 3))
                : (((rng() & 31ULL) == 0ULL) ? 0.45f : base_noise);
            u32 c0 = edge_to_circle[2U * u];
            u32 c1 = edge_to_circle[2U * u + 1U];
            if (rng() & 1ULL) {
                resample_circle(c0, true, true, step_noise);
                if (is_win_bad(u) && c1 != c0) resample_circle(c1, true, true, step_noise);
            } else {
                resample_circle(c1, true, true, step_noise);
                if (is_win_bad(u) && c0 != c1) resample_circle(c0, true, true, step_noise);
            }
            if (bad_list.size() < best_bad_out) {
                best_bad_out = static_cast<u32>(bad_list.size());
                best_edge_val = edge_val;
                if (best_bad_out == 0) {
                    if (stop_flag) stop_flag->store(true, std::memory_order_relaxed);
                    break;
                }
            }
        }
        if (best_edge_val.empty()) {
            best_bad_out = static_cast<u32>(bad_list.size());
            best_edge_val = edge_val;
        }
    }

    // Exact majorized Kolmogorov-Zabih s-t Min-Cut WITH cross-repair (w01 < 0) & self-edge handling!
    u32 mincut_combine(std::vector<uint8_t>& A, const std::vector<uint8_t>& B) const {
        int nc = static_cast<int>(circles.size());
        int SRC = nc, SNK = nc + 1;
        Dinic dinic(nc + 2);
        std::vector<int> bias(nc, 0);

        for (u32 u = 0; u < N_win; ++u) {
            if (is_ignored_win[u]) continue;
            uint8_t a0 = A[2U * u], a1 = A[2U * u + 1U];
            uint8_t b0 = B[2U * u], b1 = B[2U * u + 1U];
            if (a0 == b0 && a1 == b1) continue;

            int8_t pv = pin_val[u];
            int f00 = (a0 != a1 || (pv >= 0 && a0 != static_cast<uint8_t>(pv))) ? 1 : 0;
            int f01 = (a0 != b1 || (pv >= 0 && a0 != static_cast<uint8_t>(pv))) ? 1 : 0;
            int f10 = (b0 != a1 || (pv >= 0 && b0 != static_cast<uint8_t>(pv))) ? 1 : 0;
            int f11 = (b0 != b1 || (pv >= 0 && b0 != static_cast<uint8_t>(pv))) ? 1 : 0;

            int c0 = static_cast<int>(edge_to_circle[2U * u]);
            int c1 = static_cast<int>(edge_to_circle[2U * u + 1U]);
            if (c0 == c1) {
                bias[c0] += 2 * (f11 - f00);
                continue;
            }

            int w01 = (f01 + f10) - (f00 + f11);
            if (w01 < 0) {
                // Non-submodular cross-repair! Majorize tightly at (0,0) and the cross-repair state:
                // Case 1: f01 == 0 (c0 from A, c1 from B fixes a joint defect f00=1, f11=1):
                // g(z0, z1) = 1 + z0 - z1 -> 2*g = 2 + 2*z0 - 2*z1 (exact at (0,0),(0,1),(1,1); 2>=f10 at (1,0)).
                // Case 2: f10 == 0 (c0 from B, c1 from A fixes a joint defect):
                // g(z0, z1) = 1 - z0 + z1 -> 2*g = 2 - 2*z0 + 2*z1.
                if (f01 == 0) {
                    bias[c0] += 2;
                    bias[c1] -= 2;
                } else if (f10 == 0) {
                    bias[c0] -= 2;
                    bias[c1] += 2;
                }
                continue;
            }

            int u0 = (f10 + f11) - (f00 + f01);
            int u1 = (f01 + f11) - (f00 + f10);
            bias[c0] += u0;
            bias[c1] += u1;
            if (w01 > 0) {
                dinic.add_undir_edge(c0, c1, w01);
            }
        }

        for (int c = 0; c < nc; ++c) {
            if (circles[c].period <= 2) {
                dinic.add_dir_edge(SRC, c, 100000000);
                continue;
            }
            if (bias[c] > 0) {
                dinic.add_dir_edge(SRC, c, bias[c]);
            } else if (bias[c] < 0) {
                dinic.add_dir_edge(c, SNK, -bias[c]);
            }
        }

        dinic.max_flow(SRC, SNK);
        auto vis = dinic.source_side(SRC);

        for (int c = 0; c < nc; ++c) {
            if (circles[c].period <= 2) continue;
            if (!vis[c]) {
                const Circle& C = circles[c];
                const u32* ce = &flat_edges[C.start_idx];
                for (int i = 0; i < C.period; ++i) {
                    A[ce[i]] = B[ce[i]];
                }
            }
        }
        return count_bad(A);
    }

    bool verify_two_table_primary(const std::vector<uint8_t>& table) const {
        if (table.size() != N_win) return false;
        for (u32 u = 0; u < N_win; ++u) if (table[u] >= w) return false;
        u32 follow_u = alt_b - 1U;
        auto is_unk = [&](u32 u) -> bool {
            return u == 0U || u == alt_a || u == alt_b || (w == 3 && u == follow_u);
        };
        i64 total_paid = 0;
        u32 low_mask = N_win - 1U;
        for (u32 x = 1U; x < N_edge; ++x) {
            u32 u = x >> 1, v = x & low_mask;
            int charge = 0;
            if (w == 3 && (u == follow_u || v == follow_u)) {
                if (u == alt_a && v == follow_u) {
                    // Paired with (alt_a>>1 -> alt_a): together they pay 1 charge on W_0!
                    charge = 0;
                } else if (v == follow_u) {
                    // ((1<<20)|alt_a -> follow_u): 0 -> b in {0,1} pays 1 charge!
                    if (table[u] != 0U) return false;
                    charge = 1;
                } else {
                    // (follow_u -> 699048 or 699049): b in {0,1} -> v in {1,2} pays 1 charge!
                    if (table[v] < 1U) return false;
                    charge = 1;
                }
            } else if (w == 3 && u == (alt_a >> 1) && v == alt_a) {
                if (table[u] != 1U) return false;
                charge = 1;
            } else if (is_unk(u)) {
                if (is_unk(v)) {
                    if (!((u == alt_a && v == alt_b) || (u == alt_b && v == alt_a))) return false;
                    continue;
                }
                if (table[v] != static_cast<uint8_t>(w - 1)) return false;
                charge = 1;
            } else if (is_unk(v)) {
                if (table[u] != 0U) return false;
                charge = 1;
            } else {
                int j = 1 + int(table[v]) - int(table[u]);
                if (j < 0 || j > w) return false;
                charge = (j > 0) ? 1 : 0;
            }
            total_paid += charge;
        }
        i64 expected = binary_bound(n, w) - 2;
        std::cout << "  [verify_two_table_primary] total_paid=" << total_paid << " expected=" << expected << std::endl;
        return total_paid == expected;
    }

    bool solve(int num_threads, int max_rounds, u64 init_iters, const std::string& snap_in, const std::string& out_path) const {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<uint8_t>> pop_edges(num_threads, std::vector<uint8_t>(N_edge, 0));
        std::vector<std::vector<uint8_t>> best_edges(num_threads);
        std::vector<std::vector<float>> pop_wt(num_threads, std::vector<float>(N_win, 1.0f));
        std::vector<u32> best_bad(num_threads, UINT32_MAX);

        std::vector<uint8_t> elite;
        u32 elite_bad = UINT32_MAX;
        if (!snap_in.empty()) {
            std::ifstream in(snap_in, std::ios::binary);
            if (in.good()) {
                elite.resize(N_edge);
                in.read(reinterpret_cast<char*>(elite.data()), static_cast<std::streamsize>(N_edge));
                if (in.gcount() == static_cast<std::streamsize>(N_edge)) {
                    std::mt19937_64 r0(42);
                    std::vector<uint8_t> dummy_best;
                    u32 db = UINT32_MAX;
                    std::vector<float> dwt(N_win, 1.0f);
                    std::vector<u32> bl;
                    std::vector<int32_t> bp(N_win, -1);
                    run_local_updates(elite, dummy_best, db, mrcoven_pref, dwt, bl, bp, r0, 0, 0, false, nullptr);
                    elite_bad = count_bad(elite);
                    std::cout << "  [Loaded warm snapshot " << snap_in << "] initial elite_bad=" << elite_bad << std::endl;
                } else {
                    elite.clear();
                }
            }
        }

        auto recombine_all = [&](const char* label, int rnd_num) {
            for (int t = 0; t < num_threads; ++t) {
                if (best_edges[t].empty()) {
                    best_edges[t] = pop_edges[t];
                    best_bad[t] = count_bad(pop_edges[t]);
                }
            }
            std::vector<int> ord(num_threads);
            std::iota(ord.begin(), ord.end(), 0);
            std::sort(ord.begin(), ord.end(), [&](int a, int b) { return best_bad[a] < best_bad[b]; });

            // 8-way s-t min-cut across ALL 8 aligned peak snapshots FIRST!
            std::vector<uint8_t> fresh_elite = best_edges[ord[0]];
            u32 fresh_cut = best_bad[ord[0]];
            for (int i = 1; i < num_threads && fresh_cut > 0; ++i) {
                fresh_cut = mincut_combine(fresh_elite, best_edges[ord[i]]);
            }
            // One second pass in reverse order to catch multi-way synergies!
            for (int i = num_threads - 1; i >= 0 && fresh_cut > 0; --i) {
                fresh_cut = mincut_combine(fresh_elite, best_edges[ord[i]]);
            }

            if (elite.empty() || fresh_cut < elite_bad) {
                if (!elite.empty() && fresh_cut > 0) {
                    fresh_cut = mincut_combine(fresh_elite, elite);
                }
                elite = std::move(fresh_elite);
                elite_bad = fresh_cut;
            } else if (elite_bad > 0) {
                elite_bad = mincut_combine(elite, fresh_elite);
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "  [" << label << " " << rnd_num << " @ " << dt << "s] peak_bads=(" << best_bad[ord[0]]
                      << ".." << best_bad[ord.back()] << ") fresh_8way_cut=" << fresh_cut
                      << " -> elite_bad=" << elite_bad << std::endl;
        };

        std::atomic<bool> solved_flag{false};
        {
            std::vector<std::thread> pool;
            for (int t = 0; t < num_threads; ++t) {
                pool.emplace_back([&, t]() {
                    std::mt19937_64 rng(20260500ULL + static_cast<u64>(t) * 133337ULL);
                    std::vector<u32> bl;
                    std::vector<int32_t> bp(N_win, -1);
                    run_local_updates(pop_edges[t], best_edges[t], best_bad[t], mrcoven_pref, pop_wt[t],
                                      bl, bp, rng, t, init_iters, true, &solved_flag);
                });
            }
            for (auto& th : pool) th.join();
        }
        recombine_all("Phase", 1);

        // Phase 2: Pure Wide-Spectrum Bubble-Ratchet Polish on elite (spanning 100 .. 2,500,000 steps!)
        // Every round saves elite to out_path + ".snap_edges" whenever elite_bad <= 10!
        static const u64 polish_scales[8] = {100ULL, 500ULL, 2500ULL, 12000ULL, 55000ULL, 220000ULL, 800000ULL, 2500000ULL};

        auto save_snap = [&]() {
            std::ofstream snap_out(out_path + ".snap_edges", std::ios::binary);
            snap_out.write(reinterpret_cast<const char*>(elite.data()), static_cast<std::streamsize>(elite.size()));
        };
        if (elite_bad > 0 && elite_bad <= 25) save_snap();

        for (int pr = 1; pr <= max_rounds && elite_bad > 0; ++pr) {
            std::vector<std::vector<uint8_t>> b_end(num_threads);
            std::vector<std::vector<uint8_t>> b_best(num_threads);
            std::vector<u32> b_bad(num_threads, UINT32_MAX);
            std::vector<std::thread> pool;
            for (int t = 0; t < num_threads; ++t) {
                pool.emplace_back([&, t, pr]() {
                    std::mt19937_64 rng(99990000ULL + static_cast<u64>(pr * 37 + t) * 999983ULL);
                    b_end[t] = elite;
                    std::vector<float> b_wt(N_win, 1.0f);
                    std::vector<u32> bl;
                    std::vector<int32_t> bp(N_win, -1);
                    run_local_updates(b_end[t], b_best[t], b_bad[t], mrcoven_pref, b_wt,
                                      bl, bp, rng, t, polish_scales[t % 8], false, &solved_flag);
                });
            }
            for (auto& th : pool) th.join();
            u32 pre_p = elite_bad;
            for (int t = 0; t < num_threads && elite_bad > 0; ++t) {
                if (b_bad[t] == 0) { elite = b_best[t]; elite_bad = 0; break; }
                if (!b_best[t].empty()) elite_bad = mincut_combine(elite, b_best[t]);
                if (elite_bad > 0) elite_bad = mincut_combine(elite, b_end[t]);
            }
            if (elite_bad < pre_p || (pr % 15 == 0)) {
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cout << "  [Polish " << pr << " @ " << dt << "s] " << pre_p
                          << " -> elite_bad=" << elite_bad << std::endl;
                if (elite_bad > 0 && elite_bad < pre_p) save_snap();
            }
        }
        if (elite_bad > 0) {
            save_snap();
            std::cout << "Saved 63-pin-aligned snapshot with elite_bad=" << elite_bad << " to " << out_path << ".snap_edges" << std::endl;
        }

        if (elite_bad == 0) {
            std::vector<uint8_t> table(N_win, 0);
            for (u32 u = 0; u < N_win; ++u) {
                if (u == 0U || u == alt_a || u == alt_b || (w == 3 && u == alt_b - 1U)) table[u] = 0;
                else if (u == N_win - 1U) table[u] = elite[2U * u];
                else {
                    assert(elite[2U * u] == elite[2U * u + 1U]);
                    if (pin_val[u] >= 0) assert(elite[2U * u] == static_cast<uint8_t>(pin_val[u]));
                    table[u] = elite[2U * u];
                }
            }
            bool ok = verify_two_table_primary(table);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "*** [SOLVED n=" << n << " w=" << w << " in " << dt << "s! verify_two_table_primary=" << ok << "] ***" << std::endl;
            assert(ok);
            std::ofstream out(out_path, std::ios::binary);
            out.write(reinterpret_cast<const char*>(table.data()), static_cast<std::streamsize>(table.size()));
            return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    std::string base = "/Users/mcbee/.gemini/antigravity/brain/4dc55568-2ff5-459b-9de4-c3f07ae575c5/scratch";
    int w = (argc > 1) ? std::stoi(argv[1]) : 3;
    int n = (argc > 2) ? std::stoi(argv[2]) : 22;
    int max_rounds = (argc > 3) ? std::stoi(argv[3]) : ((n <= 18) ? 200 : 800);
    u64 init_iters = (argc > 4) ? std::stoull(argv[4]) : ((n <= 18) ? 800000ULL : 10000000ULL);
    std::string out = base + "/primary_" + std::to_string(w) + "_" + std::to_string(n - w) + ".bin";
    MinCutOrbitSolver S(n, w);
    bool ok = S.solve(8, max_rounds, init_iters, "", out);
    return ok ? 0 : 1;
}
