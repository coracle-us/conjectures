#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;

u64 ipow(u64 b, int e) {
    u64 r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

int mobius(int n) {
    int m = 1;
    for (int p = 2; p * p <= n; ++p) {
        if (n % p == 0) {
            n /= p;
            if (n % p == 0) return 0;
            m = -m;
        }
    }
    if (n > 1) m = -m;
    return m;
}

i64 necklaces_M(int q, int p) {
    i64 s = 0;
    for (int d = 1; d <= p; ++d) {
        if (p % d == 0) s += mobius(p / d) * static_cast<i64>(ipow(q, d));
    }
    return s / p;
}

i64 kille_min_charged(int q, int w, int k) {
    int L = w + k;
    i64 num = 0;
    for (int p = 1; p <= L; ++p) {
        if (L % p == 0) {
            num += necklaces_M(q, p) * ((p + w - 1) / w);
        }
    }
    return num;
}

// Cycle-Tabu Augmenting-Chain Distributive-Lattice Solver!
struct AugmentingCycleLattice {
    int q, w, k, ell, L;
    u64 N, M, q_ell_1, q_L_1;
    i64 target;

    std::vector<uint32_t> edge_cyc;
    std::vector<std::vector<u64>> cyc_verts;
    std::vector<uint8_t> cyc_min_chg;
    std::unordered_map<int, std::vector<std::vector<uint8_t>>> valid_patterns;

    void gen_patterns_for_period(int p) {
        if (valid_patterns.count(p)) return;
        int req_drops = p - ((p + w - 1) / w);
        std::vector<std::vector<uint8_t>> pats;
        std::vector<uint8_t> cur(p, 0);
        auto dfs = [&](auto& self, int idx, int drops_so_far) -> void {
            if (idx == p) {
                if (cur[0] >= int(cur[p - 1]) - 1) {
                    int tot_drops = drops_so_far + (cur[0] == int(cur[p - 1]) - 1 ? 1 : 0);
                    if (tot_drops >= req_drops) pats.push_back(cur);
                }
                return;
            }
            if (drops_so_far + (p - idx) < req_drops) return;
            int min_v = (idx == 0) ? 0 : std::max(0, int(cur[idx - 1]) - 1);
            for (int v = min_v; v < w; ++v) {
                cur[idx] = static_cast<uint8_t>(v);
                int add_d = (idx > 0 && v == int(cur[idx - 1]) - 1) ? 1 : 0;
                self(self, idx + 1, drops_so_far + add_d);
            }
        };
        dfs(dfs, 0, 0);
        valid_patterns[p] = std::move(pats);
    }

    AugmentingCycleLattice(int q_, int w_, int k_)
        : q(q_), w(w_), k(k_), ell(w_ + k_ - 1), L(w_ + k_),
          N(ipow(q_, w_ + k_ - 1)), M(ipow(q_, w_ + k_)),
          q_ell_1(ipow(q_, w_ + k_ - 2)), q_L_1(ipow(q_, w_ + k_ - 1)),
          target(kille_min_charged(q_, w_, k_)),
          edge_cyc(M, UINT32_MAX)
    {
        for (u64 B = 0; B < M; ++B) {
            if (edge_cyc[B] != UINT32_MAX) continue;
            uint32_t cid = static_cast<uint32_t>(cyc_verts.size());
            std::vector<u64> verts;
            u64 cur = B;
            while (edge_cyc[cur] == UINT32_MAX) {
                edge_cyc[cur] = cid;
                verts.push_back(cur / q);
                cur = (cur % q_L_1) * q + (cur / q_L_1);
            }
            int p = static_cast<int>(verts.size());
            gen_patterns_for_period(p);
            cyc_min_chg.push_back(static_cast<uint8_t>((p + w - 1) / w));
            cyc_verts.push_back(std::move(verts));
        }
    }

    struct Worker {
        const AugmentingCycleLattice& G;
        std::vector<uint8_t> f;
        std::vector<uint8_t> cyc_cur_chg;
        std::vector<uint32_t> exc_list;
        std::vector<int32_t> exc_pos;
        std::vector<u64> cyc_tabu;
        std::vector<std::pair<u64, uint8_t>> undo_log;
        std::vector<u64> bfs_q;
        i64 total_chg = 0;
        i64 newly_broken_tabu = 0;
        u64 cur_step = 0;

        Worker(const AugmentingCycleLattice& g)
            : G(g), f(g.N, 0), cyc_cur_chg(g.cyc_verts.size(), 0),
              exc_pos(g.cyc_verts.size(), -1), cyc_tabu(g.cyc_verts.size(), 0)
        {
            undo_log.reserve(1024);
            bfs_q.reserve(1024);
        }

        inline void sync_cyc(uint32_t cid) {
            bool is_exc = (cyc_cur_chg[cid] > G.cyc_min_chg[cid]);
            if (is_exc && exc_pos[cid] == -1) {
                exc_pos[cid] = static_cast<int32_t>(exc_list.size());
                exc_list.push_back(cid);
                if (cyc_tabu[cid] > cur_step) ++newly_broken_tabu;
            } else if (!is_exc && exc_pos[cid] != -1) {
                int32_t idx = exc_pos[cid];
                uint32_t last = exc_list.back();
                exc_list[idx] = last;
                exc_pos[last] = idx;
                exc_list.pop_back();
                exc_pos[cid] = -1;
                if (cyc_tabu[cid] > cur_step) --newly_broken_tabu;
            }
        }

        inline void set_val(u64 u, uint8_t new_val, bool record_undo = true) {
            uint8_t old_val = f[u];
            if (old_val == new_val) return;
            if (record_undo) undo_log.emplace_back(u, old_val);
            int q = G.q;
            u64 out_base = (u % G.q_ell_1) * q;
            u64 in_low = u / q;
            u64 last_d = u % q;
            for (int b = 0; b < q; ++b) {
                u64 v = out_base + b;
                if (v == u) continue;
                u64 B = u * q + b;
                int fv = f[v];
                int dc = (fv != int(new_val) - 1) - (fv != int(old_val) - 1);
                if (dc != 0) {
                    total_chg += dc;
                    uint32_t cid = G.edge_cyc[B];
                    cyc_cur_chg[cid] = static_cast<uint8_t>(int(cyc_cur_chg[cid]) + dc);
                    sync_cyc(cid);
                }
            }
            for (int a = 0; a < q; ++a) {
                u64 x = static_cast<u64>(a) * G.q_ell_1 + in_low;
                if (x == u) continue;
                u64 B = x * q + last_d;
                int fx = f[x];
                int dc = (int(new_val) != fx - 1) - (int(old_val) != fx - 1);
                if (dc != 0) {
                    total_chg += dc;
                    uint32_t cid = G.edge_cyc[B];
                    cyc_cur_chg[cid] = static_cast<uint8_t>(int(cyc_cur_chg[cid]) + dc);
                    sync_cyc(cid);
                }
            }
            f[u] = new_val;
        }

        inline void rollback() {
            while (!undo_log.empty()) {
                auto [u, old_val] = undo_log.back();
                undo_log.pop_back();
                set_val(u, old_val, false);
            }
        }

        std::tuple<bool, i64, i64> project_cycle(const std::vector<u64>& verts, const std::vector<uint8_t>& pat) {
            undo_log.clear();
            newly_broken_tabu = 0;
            i64 c0 = total_chg;
            size_t p = verts.size();
            int q = G.q, w = G.w;

            bfs_q.clear();
            for (size_t i = 0; i < p; ++i) {
                if (f[verts[i]] < pat[i]) {
                    set_val(verts[i], pat[i], true);
                    bfs_q.push_back(verts[i]);
                }
            }
            for (size_t h = 0; h < bfs_q.size(); ++h) {
                u64 u = bfs_q[h];
                int req = int(f[u]) - 1;
                if (req <= 0) continue;
                u64 out_base = (u % G.q_ell_1) * q;
                for (int b = 0; b < q; ++b) {
                    u64 v = out_base + b;
                    if (f[v] < req) {
                        set_val(v, static_cast<uint8_t>(req), true);
                        bfs_q.push_back(v);
                    }
                }
            }

            bfs_q.clear();
            for (size_t i = 0; i < p; ++i) {
                if (f[verts[i]] > pat[i]) {
                    set_val(verts[i], pat[i], true);
                    bfs_q.push_back(verts[i]);
                }
            }
            for (size_t h = 0; h < bfs_q.size(); ++h) {
                u64 v = bfs_q[h];
                int lim = int(f[v]) + 1;
                if (lim >= w - 1) continue;
                u64 in_low = v / q;
                for (int a = 0; a < q; ++a) {
                    u64 x = static_cast<u64>(a) * G.q_ell_1 + in_low;
                    if (f[x] > lim) {
                        set_val(x, static_cast<uint8_t>(lim), true);
                        bfs_q.push_back(x);
                    }
                }
            }

            for (size_t i = 0; i < p; ++i) {
                if (f[verts[i]] != pat[i]) {
                    rollback();
                    return {false, 0, 0};
                }
            }
            return {true, total_chg - c0, newly_broken_tabu};
        }

        void init_feasible(std::mt19937_64& rng) {
            int q = G.q, w = G.w, ell = G.ell;
            int perm[4] = {0, 1, 2, 3};
            std::shuffle(perm, perm + q, rng);
            bool shorter_wins = (rng() & 1);
            for (u64 u = 0; u < G.N; ++u) {
                u64 tmp = u;
                int digits[32];
                for (int i = ell - 1; i >= 0; --i) { digits[i] = perm[tmp % q]; tmp /= q; }
                int best_p = 0;
                for (int p = 1; p < ell; ++p) {
                    int len1 = ell - p, len2 = ell - best_p;
                    int mlen = std::min(len1, len2), cmp = 0;
                    for (int t = 0; t < mlen; ++t) {
                        if (digits[p + t] != digits[best_p + t]) { cmp = (digits[p + t] < digits[best_p + t]) ? -1 : 1; break; }
                    }
                    bool win = (cmp < 0) || (cmp == 0 && (shorter_wins ? (len1 < len2) : (len1 > len2)));
                    if (win) best_p = p;
                }
                f[u] = static_cast<uint8_t>(best_p % w);
            }
            bool changed = true;
            while (changed) {
                changed = false;
                for (u64 B = 0; B < G.M; ++B) {
                    u64 u = B / q, v = B % G.N;
                    if (f[v] < int(f[u]) - 1) {
                        f[v] = static_cast<uint8_t>(f[u] - 1);
                        changed = true;
                    }
                }
            }
            exc_list.clear();
            std::fill(exc_pos.begin(), exc_pos.end(), -1);
            std::fill(cyc_cur_chg.begin(), cyc_cur_chg.end(), 0);
            std::fill(cyc_tabu.begin(), cyc_tabu.end(), 0);
            total_chg = 0;
            for (u64 B = 0; B < G.M; ++B) {
                u64 u = B / q, v = B % G.N;
                if (f[v] != int(f[u]) - 1) {
                    ++total_chg;
                    cyc_cur_chg[G.edge_cyc[B]] += 1;
                }
            }
            for (uint32_t cid = 0; cid < G.cyc_verts.size(); ++cid) sync_cyc(cid);
        }
    };

    bool solve_parallel(int num_threads, u64 steps_per_thread, i64& global_best_chg, std::vector<uint8_t>& global_best_f) {
        std::atomic<bool> found{false};
        std::atomic<i64> atomic_best{INT64_MAX};
        std::mutex mtx;

        auto worker_fn = [&](int tid) {
            Worker W(*this);
            std::mt19937_64 rng(202600 + tid * 10007);
            W.init_feasible(rng);
            i64 local_best = W.total_chg;
            std::vector<uint8_t> local_best_f = W.f;
            {
                std::lock_guard<std::mutex> lk(mtx);
                if (local_best < global_best_chg) {
                    global_best_chg = local_best;
                    global_best_f = local_best_f;
                    atomic_best.store(local_best);
                    if (local_best == target) found.store(true);
                }
            }

            for (u64 step = 1; step <= steps_per_thread && !found.load(std::memory_order_relaxed); ++step) {
                W.cur_step = step;
                if (W.exc_list.empty() || W.total_chg == target) {
                    std::lock_guard<std::mutex> lk(mtx);
                    global_best_chg = W.total_chg;
                    global_best_f = W.f;
                    atomic_best.store(W.total_chg);
                    found.store(true);
                    return;
                }

                uint32_t cid = W.exc_list[rng() % W.exc_list.size()];
                const auto& verts = cyc_verts[cid];
                int p = static_cast<int>(verts.size());
                if (p <= 1) continue;
                const auto& pats = valid_patterns.at(p);

                // When exc_list is small (<= 40), scan more candidate patterns (up to 36) to find true augmenting chains!
                int K = (W.exc_list.size() <= 40) ? std::min<int>(36, static_cast<int>(pats.size()))
                                                  : std::min<int>(12, static_cast<int>(pats.size()));

                int best_pidx = -1;
                i64 best_dc = INT64_MAX;
                i64 best_score = INT64_MAX; // 2 * dc + tabu_breaks!

                if ((rng() & 15) == 0) {
                    int pidx = static_cast<int>(rng() % pats.size());
                    auto [ok, dc, tb] = W.project_cycle(verts, pats[pidx]);
                    if (!ok) continue;
                    best_pidx = pidx;
                    best_dc = dc;
                } else {
                    int offset = static_cast<int>(rng() % pats.size());
                    int stride = (static_cast<int>(pats.size()) > K) ? std::max(1, static_cast<int>(pats.size()) / K) : 1;
                    for (int s = 0; s < K; ++s) {
                        int pidx = (offset + s * stride) % static_cast<int>(pats.size());
                        auto [ok, dc, tb] = W.project_cycle(verts, pats[pidx]);
                        if (ok) {
                            W.rollback();
                            // Augmenting-chain score: strongly prefer dc < 0, and among dc == 0 prefer tb == 0 (breaking NON-TABU cycles)!
                            i64 sc = 4 * dc + 3 * tb;
                            if (sc < best_score || (sc == best_score && (rng() & 1))) {
                                best_score = sc;
                                best_dc = dc;
                                best_pidx = pidx;
                            }
                        }
                    }
                    if (best_pidx == -1) continue;
                    auto [ok, dc, tb] = W.project_cycle(verts, pats[best_pidx]);
                    (void)tb;
                    assert(ok && dc == best_dc);
                }

                if (W.total_chg < local_best) {
                    local_best = W.total_chg;
                    local_best_f = W.f;
                    if (local_best < atomic_best.load(std::memory_order_relaxed)) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (local_best < global_best_chg) {
                            global_best_chg = local_best;
                            global_best_f = local_best_f;
                            atomic_best.store(local_best);
                            if (local_best == target) {
                                found.store(true);
                                std::cout << "  *** [Thread " << tid << "] HIT EXACT TARGET " << target
                                          << " at step " << step << "! ***\n";
                                return;
                            }
                        }
                    }
                }

                // Different threads run slightly staggered temperatures (Parallel Tempering / Multi-T)!
                double base_T = 0.08 + 0.06 * tid; // 0.08 .. 0.50 across 8 threads!
                double wave = 0.5 * (1.0 + std::cos(2.0 * 3.141592653589793 * double(step) / 1500000.0));
                double T = base_T + 0.35 * wave * (1.0 - 0.5 * double(step) / double(steps_per_thread));

                bool accept = (best_dc <= 0) || (std::generate_canonical<double, 53>(rng) < std::exp(-double(best_dc) / T));
                if (accept) {
                    // Mark cid tabu so neighbors don't immediately ping-pong back into cid!
                    u64 tenure = 16 + (rng() % 32);
                    W.cyc_tabu[cid] = step + tenure;
                } else {
                    W.rollback();
                }

                // Periodic snap-to-best if drifted too far
                if ((step % 500000ULL) == 0 && W.total_chg > local_best + 25) {
                    W.f = local_best_f;
                    W.exc_list.clear();
                    std::fill(W.exc_pos.begin(), W.exc_pos.end(), -1);
                    std::fill(W.cyc_cur_chg.begin(), W.cyc_cur_chg.end(), 0);
                    W.total_chg = 0;
                    for (u64 B = 0; B < M; ++B) {
                        u64 u = B / q, v = B % N;
                        if (W.f[v] != int(W.f[u]) - 1) {
                            ++W.total_chg;
                            W.cyc_cur_chg[edge_cyc[B]] += 1;
                        }
                    }
                    for (uint32_t c = 0; c < cyc_verts.size(); ++c) W.sync_cyc(c);
                }

                if (tid == 0 && (step % 2000000ULL) == 0) {
                    std::cout << "  [T0 step " << (step / 1000000ULL) << "M] global_best="
                              << atomic_best.load() << " (gap=" << (atomic_best.load() - target) << ")\n";
                }
            }
        };

        global_best_chg = INT64_MAX;
        std::vector<std::thread> pool;
        for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker_fn, t);
        for (auto& th : pool) th.join();
        return global_best_chg == target;
    }
};

int main() {
    // 1. Binary (5, 6) [target = 560/2048] — verify cycle-tabu augmenting chain closes that final 1-cycle gap!
    {
        auto t0 = std::chrono::steady_clock::now();
        AugmentingCycleLattice s2(2, 5, 6);
        i64 bc = -1; std::vector<uint8_t> bf;
        bool ok = s2.solve_parallel(8, 1000000ULL, bc, bf);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "q=2 (5,6) [" << dt << "s]: ok=" << ok << " best=" << bc << "/2048 (target=560)\n";
    }
    // 2. DNA (4, 5) [target = 87384/262144 = 10923/32768] across 8 parallel threads!
    {
        auto t0 = std::chrono::steady_clock::now();
        AugmentingCycleLattice s4(4, 4, 5);
        i64 bc = -1; std::vector<uint8_t> bf;
        bool ok = s4.solve_parallel(8, 15000000ULL, bc, bf);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "q=4 (4,5) [" << dt << "s]: ok=" << ok << " best=" << bc << "/262144 (target=87384, gap=" << (bc - 87384) << ")\n";
        // Save best_f regardless (exact if gap==0, or record-low upper bound!)
        std::ofstream out("/Users/mcbee/.gemini/antigravity/brain/4dc55568-2ff5-459b-9de4-c3f07ae575c5/scratch/dna_w4_k5_best.txt");
        for (size_t i = 0; i < bf.size(); ++i) out << int(bf[i]) << (i + 1 == bf.size() ? "\n" : " ");
    }
    return 0;
}
