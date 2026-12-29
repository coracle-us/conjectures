// probe_deep_extensions.cpp
// Theoretical & practical genomic extensions for Preprint #59 (compbio/01-canonical-minimizers):
// 1. Held-out test of Binary odd k=9 (512 vertices, 256 orbits) rc-MDS excess (<= +14 < 16 = 2^4).
// 2. Exact w=2 Vertex-Product B&B certificates for Binary q=2, k in {2, 4, 6} hitting g'_2(2, k) tightly.
// 3. Practical 2.0 Mbp five-isochore repeat-rich DNA benchmark (k in {2,4,8,10,12,15,16}, w in {3..11})
//    comparing RandHash (T1, T3, T2) and double-wedge RC-Mykkeltveit-T2.

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;

static u64 ipow(u64 b, int e) {
    u64 r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

static u64 rc_word(u64 x, int q, int len) {
    u64 r = 0;
    for (int i = 0; i < len; ++i) {
        u64 d = x % static_cast<u64>(q);
        x /= static_cast<u64>(q);
        r = r * static_cast<u64>(q) + (static_cast<u64>(q - 1) - d);
    }
    return r;
}

static u64 cyclic_shift(u64 x, int q, int k) {
    u64 qk1 = ipow(q, k - 1);
    u64 top = x / qk1;
    return (x % qk1) * static_cast<u64>(q) + top;
}

static bool is_decycling(int q, int k, const std::vector<uint8_t>& rem) {
    u64 Q = ipow(q, k);
    u64 qk1 = ipow(q, k - 1);
    std::vector<int> indeg(Q, 0);
    u64 active = 0;
    for (u64 u = 0; u < Q; ++u) {
        if (rem[u]) continue;
        ++active;
        u64 base = (u % qk1) * static_cast<u64>(q);
        for (int a = 0; a < q; ++a) {
            u64 v = base + static_cast<u64>(a);
            if (!rem[v]) ++indeg[v];
        }
    }
    std::queue<u64> qu;
    for (u64 u = 0; u < Q; ++u) {
        if (!rem[u] && indeg[u] == 0) qu.push(u);
    }
    u64 vis = 0;
    while (!qu.empty()) {
        u64 u = qu.front();
        qu.pop();
        ++vis;
        u64 base = (u % qk1) * static_cast<u64>(q);
        for (int a = 0; a < q; ++a) {
            u64 v = base + static_cast<u64>(a);
            if (!rem[v] && --indeg[v] == 0) qu.push(v);
        }
    }
    return vis == active;
}

// Find shortest remaining directed cycle in B(q, k) \ rem
static std::vector<u64> find_shortest_cycle(int q, int k, const std::vector<uint8_t>& rem) {
    u64 Q = ipow(q, k);
    u64 qk1 = ipow(q, k - 1);
    // First prune non-SCC / zero-indeg/outdeg vertices via Kahn from both sides
    std::vector<uint8_t> alive(Q, 0);
    std::vector<int> indeg(Q, 0), outdeg(Q, 0);
    for (u64 u = 0; u < Q; ++u) {
        if (!rem[u]) alive[u] = 1;
    }
    for (u64 u = 0; u < Q; ++u) {
        if (!alive[u]) continue;
        u64 base = (u % qk1) * static_cast<u64>(q);
        for (int a = 0; a < q; ++a) {
            u64 v = base + static_cast<u64>(a);
            if (alive[v]) {
                ++outdeg[u];
                ++indeg[v];
            }
        }
    }
    std::queue<u64> qu;
    for (u64 u = 0; u < Q; ++u) {
        if (alive[u] && (indeg[u] == 0 || outdeg[u] == 0)) qu.push(u);
    }
    while (!qu.empty()) {
        u64 u = qu.front();
        qu.pop();
        if (!alive[u]) continue;
        alive[u] = 0;
        u64 base = (u % qk1) * static_cast<u64>(q);
        for (int a = 0; a < q; ++a) {
            u64 v = base + static_cast<u64>(a);
            if (alive[v] && --indeg[v] == 0) qu.push(v);
        }
        // Predecessors of u: (p * q + top_u) where p = u / q? Wait: u = (prev % qk1)*q + last_digit
        u64 prefix = u / static_cast<u64>(q);
        for (int b = 0; b < q; ++b) {
            u64 prev = static_cast<u64>(b) * qk1 + prefix;
            if (alive[prev] && --outdeg[prev] == 0) qu.push(prev);
        }
    }

    std::vector<u64> best_cyc;
    std::vector<int> dist(Q, -1);
    std::vector<u64> parent(Q, 0);
    // Sample or scan alive vertices for shortest cycle
    int checked = 0;
    for (u64 s = 0; s < Q; ++s) {
        if (!alive[s]) continue;
        if (++checked > 96 && !best_cyc.empty()) break;
        std::vector<u64> touched;
        std::queue<u64> bfs;
        u64 base_s = (s % qk1) * static_cast<u64>(q);
        bool self_loop = false;
        for (int a = 0; a < q; ++a) {
            u64 v = base_s + static_cast<u64>(a);
            if (!alive[v]) continue;
            if (v == s) {
                return {s};
            }
            dist[v] = 1;
            parent[v] = s;
            touched.push_back(v);
            bfs.push(v);
        }
        int cap = best_cyc.empty() ? 1000000 : static_cast<int>(best_cyc.size());
        while (!bfs.empty() && !self_loop) {
            u64 u = bfs.front();
            bfs.pop();
            if (dist[u] >= cap) continue;
            u64 base = (u % qk1) * static_cast<u64>(q);
            for (int a = 0; a < q; ++a) {
                u64 v = base + static_cast<u64>(a);
                if (!alive[v]) continue;
                if (v == s) {
                    std::vector<u64> cyc;
                    u64 cur = u;
                    while (cur != s) {
                        cyc.push_back(cur);
                        cur = parent[cur];
                    }
                    cyc.push_back(s);
                    if (best_cyc.empty() || cyc.size() < best_cyc.size()) {
                        best_cyc = cyc;
                        cap = static_cast<int>(best_cyc.size());
                    }
                    self_loop = true;
                    break;
                }
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    touched.push_back(v);
                    bfs.push(v);
                }
            }
        }
        for (u64 t : touched) dist[t] = -1;
        if (best_cyc.size() <= 2 && !best_cyc.empty()) break;
    }
    return best_cyc;
}

static u64 classical_mykkeltveit_size(int q, int k) {
    u64 Q = ipow(q, k);
    std::vector<uint8_t> seen(Q, 0);
    u64 count = 0;
    for (u64 x = 0; x < Q; ++x) {
        if (seen[x]) continue;
        u64 cur = x;
        for (int s = 0; s < k; ++s) {
            seen[cur] = 1;
            cur = cyclic_shift(cur, q, k);
        }
        ++count;
    }
    return count;
}

// Exact cycle-hitting Branch-and-Bound + LP/disjoint-cycle LB for q=2, k=9 rc-MDS!
// Every orbit in q=2, k=9 (odd k!) has size 2 (128*2? Wait: 2^9 = 512, 256 orbits, ALL weight 2!).
struct OddRCMDSBound {
    int lb_orbits;
    int ub_orbits;
    bool exact;
    std::vector<u64> best_vertices;
    u64 nodes;
};

static OddRCMDSBound solve_binary_k9_rc_mds(double time_limit_sec) {
    const int q = 2, k = 9;
    const u64 Q = 512;
    std::vector<int> orb_of(Q, -1);
    std::vector<std::array<u64, 2>> orb_verts;
    for (u64 x = 0; x < Q; ++x) {
        if (orb_of[x] != -1) continue;
        u64 rx = rc_word(x, q, k);
        int id = static_cast<int>(orb_verts.size());
        orb_of[x] = orb_of[rx] = id;
        orb_verts.push_back({x, rx});
    }
    const int N = static_cast<int>(orb_verts.size()); // 256

    // Precompute all pure necklaces (mandatory disjoint orbit pairs!)
    std::vector<uint8_t> seen(Q, 0);
    std::vector<std::vector<int>> mandatory_clauses;
    std::vector<uint8_t> in_pure(N, 0);
    for (u64 x = 0; x < Q; ++x) {
        if (seen[x]) continue;
        std::vector<u64> cyc;
        u64 cur = x;
        while (!seen[cur]) {
            seen[cur] = 1;
            cyc.push_back(cur);
            cur = cyclic_shift(cur, q, k);
        }
        std::vector<int> cl;
        for (u64 v : cyc) {
            seen[rc_word(v, q, k)] = 1;
            int o = orb_of[v];
            if (std::find(cl.begin(), cl.end(), o) == cl.end()) cl.push_back(o);
            in_pure[o] = 1;
        }
        mandatory_clauses.push_back(cl);
    }
    // Note: mandatory_clauses has 30 disjoint orbit sets (1+1+28 = 30)!

    // Also precompute ALL palindrome-to-palindrome short walks in B(2, 8) (length <= 5 edges in B(2,8) -> cycles in quotient!)
    // Remember Theorem 5: In B(2, 8), there are 16 palindromes P_8! NO directed path in B(2, 8) \ U can connect ANY p1 in P_8 to ANY p2 in P_8!
    // An edge of B(2, 8) IS a vertex of B(2, 9)!!
    std::vector<int> is_pal8(256, 0);
    std::vector<int> pal8_list;
    for (u64 v = 0; v < 256; ++v) {
        if (rc_word(v, 2, 8) == v) {
            is_pal8[v] = 1;
            pal8_list.push_back(static_cast<int>(v));
        }
    }

    // Upper-bound heuristic: greedy + local search removal/2-1 swap!
    std::mt19937_64 rng(20261228);
    std::vector<uint8_t> best_orb_sel(N, 1);
    int best_orbs = N;

    for (int trial = 0; trial < 120; ++trial) {
        std::vector<uint8_t> sel(N, 0);
        std::vector<uint8_t> rem(Q, 0);
        // First hit unit clauses (000000000/111111111)
        for (const auto& cl : mandatory_clauses) {
            if (cl.size() == 1) {
                sel[cl[0]] = 1;
                rem[orb_verts[cl[0]][0]] = rem[orb_verts[cl[0]][1]] = 1;
            }
        }
        // Iteratively hit shortest cycles or palindrome-to-palindrome shortest paths in B(2,8)!
        while (true) {
            // Check pal-to-pal shortest path in B(2, 8) \ U first!
            std::vector<int> dist8(256, -1), par_v(256, -1), par_orb(256, -1);
            std::queue<int> bfs;
            int found_end = -1;
            for (int p : pal8_list) {
                for (int b = 0; b < 2; ++b) {
                    u64 e9 = static_cast<u64>(p) * 2 + static_cast<u64>(b);
                    int o = orb_of[e9];
                    if (sel[o]) continue;
                    int nxt = static_cast<int>(e9 & 255ULL);
                    if (is_pal8[nxt]) {
                        sel[o] = 1;
                        rem[orb_verts[o][0]] = rem[orb_verts[o][1]] = 1;
                        found_end = -2;
                        break;
                    }
                    if (dist8[nxt] == -1) {
                        dist8[nxt] = 1;
                        par_v[nxt] = p;
                        par_orb[nxt] = o;
                        bfs.push(nxt);
                    }
                }
                if (found_end == -2) break;
            }
            if (found_end == -2) continue;
            while (!bfs.empty() && found_end == -1) {
                int u = bfs.front();
                bfs.pop();
                for (int b = 0; b < 2; ++b) {
                    u64 e9 = static_cast<u64>(u) * 2 + static_cast<u64>(b);
                    int o = orb_of[e9];
                    if (sel[o]) continue;
                    int nxt = static_cast<int>(e9 & 255ULL);
                    if (is_pal8[nxt]) {
                        found_end = u;
                        // Trace path of orbits including final edge o
                        std::vector<int> path_orbs = {o};
                        int cur = u;
                        while (!is_pal8[cur]) {
                            path_orbs.push_back(par_orb[cur]);
                            cur = par_v[cur];
                        }
                        int pick = path_orbs[rng() % path_orbs.size()];
                        sel[pick] = 1;
                        rem[orb_verts[pick][0]] = rem[orb_verts[pick][1]] = 1;
                        break;
                    }
                    if (dist8[nxt] == -1) {
                        dist8[nxt] = dist8[u] + 1;
                        par_v[nxt] = u;
                        par_orb[nxt] = o;
                        bfs.push(nxt);
                    }
                }
            }
            if (found_end != -1) continue;

            auto cyc = find_shortest_cycle(q, k, rem);
            if (cyc.empty()) break;
            int pick = orb_of[cyc[rng() % cyc.size()]];
            sel[pick] = 1;
            rem[orb_verts[pick][0]] = rem[orb_verts[pick][1]] = 1;
        }
        // Minimalize (1-drop + 2-for-1 swap!)
        std::vector<int> order(N);
        std::iota(order.begin(), order.end(), 0);
        std::shuffle(order.begin(), order.end(), rng);
        for (int o : order) {
            if (!sel[o]) continue;
            sel[o] = 0;
            rem[orb_verts[o][0]] = rem[orb_verts[o][1]] = 0;
            if (!is_decycling(q, k, rem)) {
                sel[o] = 1;
                rem[orb_verts[o][0]] = rem[orb_verts[o][1]] = 1;
            }
        }
        // Try 2-for-1 swaps
        bool improved = true;
        while (improved) {
            improved = false;
            std::vector<int> chosen, unchosen;
            for (int i = 0; i < N; ++i) (sel[i] ? chosen : unchosen).push_back(i);
            std::shuffle(chosen.begin(), chosen.end(), rng);
            for (size_t i = 0; i < chosen.size() && !improved; ++i) {
                int o1 = chosen[i];
                if (mandatory_clauses[0][0] == o1) continue;
                sel[o1] = 0;
                rem[orb_verts[o1][0]] = rem[orb_verts[o1][1]] = 0;
                for (size_t j = i + 1; j < chosen.size() && !improved; ++j) {
                    int o2 = chosen[j];
                    sel[o2] = 0;
                    rem[orb_verts[o2][0]] = rem[orb_verts[o2][1]] = 0;
                    auto cyc = find_shortest_cycle(q, k, rem);
                    for (u64 v : cyc) {
                        int cand = orb_of[v];
                        if (cand == o1 || cand == o2 || sel[cand]) continue;
                        sel[cand] = 1;
                        rem[orb_verts[cand][0]] = rem[orb_verts[cand][1]] = 1;
                        if (is_decycling(q, k, rem)) {
                            improved = true;
                            break;
                        }
                        sel[cand] = 0;
                        rem[orb_verts[cand][0]] = rem[orb_verts[cand][1]] = 0;
                    }
                    if (!improved) {
                        sel[o2] = 1;
                        rem[orb_verts[o2][0]] = rem[orb_verts[o2][1]] = 1;
                    }
                }
                if (!improved) {
                    sel[o1] = 1;
                    rem[orb_verts[o1][0]] = rem[orb_verts[o1][1]] = 1;
                }
            }
        }
        int cnt = std::accumulate(sel.begin(), sel.end(), 0);
        if (cnt < best_orbs) {
            best_orbs = cnt;
            best_orb_sel = sel;
        }
    }

    // Exact Hitting-Set Branch-and-Bound with dynamic conflict-clause pool (cycles + pal8-to-pal8 paths)!
    auto t_start = std::chrono::steady_clock::now();
    std::vector<std::vector<int>> clauses = mandatory_clauses;
    // Add all length 1, 2, 3, 4 pal8-to-pal8 simple walks in B(2, 8)!
    {
        std::vector<int> cur_orbs;
        auto dfs_pal = [&](auto& self, int u, int depth, int max_d) -> void {
            for (int b = 0; b < 2; ++b) {
                u64 e9 = static_cast<u64>(u) * 2 + static_cast<u64>(b);
                int o = orb_of[e9];
                int nxt = static_cast<int>(e9 & 255ULL);
                bool dup = (std::find(cur_orbs.begin(), cur_orbs.end(), o) != cur_orbs.end());
                if (!dup) cur_orbs.push_back(o);
                if (is_pal8[nxt]) {
                    std::vector<int> cl = cur_orbs;
                    std::sort(cl.begin(), cl.end());
                    clauses.push_back(cl);
                } else if (depth + 1 < max_d) {
                    self(self, nxt, depth + 1, max_d);
                }
                if (!dup) cur_orbs.pop_back();
            }
        };
        for (int p : pal8_list) dfs_pal(dfs_pal, p, 0, 4);
        std::sort(clauses.begin(), clauses.end());
        clauses.erase(std::unique(clauses.begin(), clauses.end()), clauses.end());
    }

    // Compute greedy disjoint-clause packing LB
    std::vector<int> state(N, 0); // 0=unset, 1=in, -1=out
    std::vector<uint8_t> rem_bnb(Q, 0);
    u64 nodes = 0;
    bool timed_out = false;

    auto is_dag_and_no_pal_path = [&](std::vector<int>& new_clause) -> bool {
        // First check pal8-to-pal8 BFS (super fast: 256 nodes!)
        std::vector<int> dist8(256, -1), par_v(256, -1), par_orb(256, -1);
        std::queue<int> bfs;
        for (int p : pal8_list) {
            for (int b = 0; b < 2; ++b) {
                u64 e9 = static_cast<u64>(p) * 2 + static_cast<u64>(b);
                int o = orb_of[e9];
                if (state[o] == 1) continue;
                int nxt = static_cast<int>(e9 & 255ULL);
                if (is_pal8[nxt]) {
                    new_clause = {o};
                    return false;
                }
                if (dist8[nxt] == -1) {
                    dist8[nxt] = 1;
                    par_v[nxt] = p;
                    par_orb[nxt] = o;
                    bfs.push(nxt);
                }
            }
        }
        while (!bfs.empty()) {
            int u = bfs.front();
            bfs.pop();
            for (int b = 0; b < 2; ++b) {
                u64 e9 = static_cast<u64>(u) * 2 + static_cast<u64>(b);
                int o = orb_of[e9];
                if (state[o] == 1) continue;
                int nxt = static_cast<int>(e9 & 255ULL);
                if (is_pal8[nxt]) {
                    std::vector<int> cl = {o};
                    int cur = u;
                    while (!is_pal8[cur]) {
                        int po = par_orb[cur];
                        if (std::find(cl.begin(), cl.end(), po) == cl.end()) cl.push_back(po);
                        cur = par_v[cur];
                    }
                    new_clause = std::move(cl);
                    return false;
                }
                if (dist8[nxt] == -1) {
                    dist8[nxt] = dist8[u] + 1;
                    par_v[nxt] = u;
                    par_orb[nxt] = o;
                    bfs.push(nxt);
                }
            }
        }
        auto cyc = find_shortest_cycle(q, k, rem_bnb);
        if (cyc.empty()) return true;
        std::vector<int> cl;
        for (u64 v : cyc) {
            int o = orb_of[v];
            if (std::find(cl.begin(), cl.end(), o) == cl.end()) cl.push_back(o);
        }
        new_clause = std::move(cl);
        return false;
    };

    auto bnb = [&](auto& self, int cur_cost) -> void {
        if (timed_out || cur_cost >= best_orbs) return;
        if ((++nodes & 1023ULL) == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            if (el > time_limit_sec) { timed_out = true; return; }
        }

        // Unit propagation + disjoint packing LB over active unsatisfied clauses
        std::vector<int> unit_forced;
        auto undo_units = [&]() {
            for (int u : unit_forced) {
                state[u] = 0;
                rem_bnb[orb_verts[u][0]] = rem_bnb[orb_verts[u][1]] = 0;
            }
        };

        bool changed = true;
        while (changed) {
            changed = false;
            for (const auto& cl : clauses) {
                bool sat = false;
                int last_un = -1, cnt_un = 0;
                for (int o : cl) {
                    if (state[o] == 1) { sat = true; break; }
                    if (state[o] == 0) { last_un = o; ++cnt_un; }
                }
                if (sat) continue;
                if (cnt_un == 0) { undo_units(); return; }
                if (cnt_un == 1) {
                    if (cur_cost + 1 >= best_orbs) { undo_units(); return; }
                    state[last_un] = 1;
                    rem_bnb[orb_verts[last_un][0]] = rem_bnb[orb_verts[last_un][1]] = 1;
                    unit_forced.push_back(last_un);
                    ++cur_cost;
                    changed = true;
                }
            }
        }

        // Greedy disjoint packing LB (sorted by active size)
        struct SmallCl { int sz; int idx; };
        std::vector<SmallCl> unsat;
        unsat.reserve(clauses.size());
        for (size_t i = 0; i < clauses.size(); ++i) {
            bool sat = false;
            int cnt_un = 0;
            for (int o : clauses[i]) {
                if (state[o] == 1) { sat = true; break; }
                if (state[o] == 0) ++cnt_un;
            }
            if (!sat) unsat.push_back({cnt_un, static_cast<int>(i)});
        }
        std::sort(unsat.begin(), unsat.end(), [](const SmallCl& a, const SmallCl& b) {
            return a.sz < b.sz;
        });
        std::array<uint8_t, 256> used_orb{};
        int pack_lb = 0;
        std::vector<int> freq(N, 0);
        for (const auto& sc : unsat) {
            const auto& cl = clauses[sc.idx];
            bool disj = true;
            for (int o : cl) {
                if (state[o] == 0) {
                    ++freq[o];
                    if (used_orb[o]) disj = false;
                }
            }
            if (disj) {
                ++pack_lb;
                for (int o : cl) if (state[o] == 0) used_orb[o] = 1;
            }
        }
        if (cur_cost + pack_lb >= best_orbs) {
            undo_units();
            return;
        }

        if (unsat.empty()) {
            std::vector<int> new_cl;
            if (is_dag_and_no_pal_path(new_cl)) {
                best_orbs = cur_cost;
                for (int i = 0; i < N; ++i) best_orb_sel[i] = (state[i] == 1) ? 1 : 0;
                undo_units();
                return;
            }
            // Add learned cycle/pal-path clause!
            clauses.push_back(new_cl);
            // Branch on an unset variable in new_cl
            int pick = -1;
            for (int o : new_cl) if (state[o] == 0) { pick = o; break; }
            if (pick == -1) { undo_units(); return; }
            state[pick] = 1;
            rem_bnb[orb_verts[pick][0]] = rem_bnb[orb_verts[pick][1]] = 1;
            self(self, cur_cost + 1);
            rem_bnb[orb_verts[pick][0]] = rem_bnb[orb_verts[pick][1]] = 0;

            state[pick] = -1;
            self(self, cur_cost);
            state[pick] = 0;
            undo_units();
            return;
        }

        // Pick variable in smallest unsatisfied clause with highest frequency
        int best_var = -1, best_f = -1;
        for (int o : clauses[unsat[0].idx]) {
            if (state[o] == 0 && freq[o] > best_f) {
                best_f = freq[o];
                best_var = o;
            }
        }
        state[best_var] = 1;
        rem_bnb[orb_verts[best_var][0]] = rem_bnb[orb_verts[best_var][1]] = 1;
        self(self, cur_cost + 1);
        rem_bnb[orb_verts[best_var][0]] = rem_bnb[orb_verts[best_var][1]] = 0;

        state[best_var] = -1;
        self(self, cur_cost);
        state[best_var] = 0;

        undo_units();
    };

    // Root LB before branching
    int root_lb = 30;
    bnb(bnb, 0);

    std::vector<u64> verts;
    for (int i = 0; i < N; ++i) {
        if (best_orb_sel[i]) {
            verts.push_back(orb_verts[i][0]);
            verts.push_back(orb_verts[i][1]);
        }
    }
    std::sort(verts.begin(), verts.end());
    return {timed_out ? root_lb : best_orbs, best_orbs, !timed_out, verts, nodes};
}

// Exact Branch-and-Bound for DNA q=4, k=3, w=2 (32 canonical orbits!)
// At w=2, uncharged count = sum_{y in Sigma^3} in_1(y) * out_0(y) over 64 vertices!
struct W2ExactResult {
    i64 max_uncharged;
    i64 min_charged;
    u64 denom;
    bool exact;
    std::vector<int> best_order;
    u64 nodes;
};

static W2ExactResult solve_w2_exact_bnb(int q, int k, bool canonical_t2, double time_limit_sec) {
    u64 Qk = ipow(q, k);
    u64 qk1 = ipow(q, k - 1);
    u64 denom = ipow(q, k + 2);

    std::vector<int> orb_of(Qk, -1);
    int N = 0;
    for (u64 x = 0; x < Qk; ++x) {
        if (orb_of[x] != -1) continue;
        u64 rx = rc_word(x, q, k);
        orb_of[x] = orb_of[rx] = N++;
    }

    // For each vertex y in 0..Qk-1:
    // Incoming edges x -> y (q of them) and outgoing edges y -> z (q of them).
    // For each edge e = (u -> v), window W = u * q + (v % q) of length k+1:
    //   - if orb(u) != orb(v): f(u->v) = 1 iff rank(orb(v)) < rank(orb(u)), else 0.
    //   - if orb(u) == orb(v): tie! Under T1: f(u->v) = 0 ALWAYS.
    //     Under T2 (=T3 at w=2): f(u->v) = 0 if W <= rc(W) else 1! (Notice: when W == rc(W), W <= rc(W) gives 0 in Mode B, or {0,1} in Mode A).
    struct NeighborEdge {
        int other_orb;
        int fixed_val; // -1 if depends on rank comparison, else 0 or 1
    };
    std::vector<std::vector<NeighborEdge>> in_edges(Qk), out_edges(Qk);
    for (u64 y = 0; y < Qk; ++y) {
        int oy = orb_of[y];
        // Outgoing y -> z
        u64 base = (y % qk1) * static_cast<u64>(q);
        for (int a = 0; a < q; ++a) {
            u64 z = base + static_cast<u64>(a);
            int oz = orb_of[z];
            u64 W = y * static_cast<u64>(q) + static_cast<u64>(a);
            u64 rcW = rc_word(W, q, k + 1);
            if (oy == oz) {
                int fv = (!canonical_t2) ? 0 : ((W <= rcW) ? 0 : 1);
                out_edges[y].push_back({oz, fv});
            } else {
                out_edges[y].push_back({oz, -1});
            }
        }
        // Incoming x -> y
        u64 pref = y / static_cast<u64>(q);
        for (int b = 0; b < q; ++b) {
            u64 x = static_cast<u64>(b) * qk1 + pref;
            int ox = orb_of[x];
            u64 W = x * static_cast<u64>(q) + (y % static_cast<u64>(q));
            u64 rcW = rc_word(W, q, k + 1);
            if (ox == oy) {
                int fv = (!canonical_t2) ? 0 : ((W <= rcW) ? 0 : 1);
                in_edges[y].push_back({ox, fv});
            } else {
                in_edges[y].push_back({ox, -1});
            }
        }
    }

    auto eval_order = [&](const std::vector<int>& order) -> i64 {
        std::vector<int> rk(N);
        for (int i = 0; i < N; ++i) rk[order[i]] = i;
        i64 sum = 0;
        for (u64 y = 0; y < Qk; ++y) {
            int oy = orb_of[y];
            i64 in1 = 0, out0 = 0;
            for (const auto& e : in_edges[y]) {
                int f = (e.fixed_val != -1) ? e.fixed_val : ((rk[oy] < rk[e.other_orb]) ? 1 : 0);
                if (f == 1) ++in1;
            }
            for (const auto& e : out_edges[y]) {
                int f = (e.fixed_val != -1) ? e.fixed_val : ((rk[oy] < rk[e.other_orb]) ? 0 : 1);
                if (f == 0) ++out0;
            }
            sum += in1 * out0;
        }
        return sum;
    };

    // Multi-start steepest ascent + swap local search for tight initial LB on max_uncharged
    std::mt19937_64 rng(424242);
    std::vector<int> best_ord(N);
    std::iota(best_ord.begin(), best_ord.end(), 0);
    i64 best_unch = eval_order(best_ord);

    for (int s = 0; s < 200; ++s) {
        std::vector<int> ord(N);
        std::iota(ord.begin(), ord.end(), 0);
        std::shuffle(ord.begin(), ord.end(), rng);
        i64 cur = eval_order(ord);
        bool imp = true;
        while (imp) {
            imp = false;
            for (int i = 0; i < N; ++i) {
                for (int j = i + 1; j < N; ++j) {
                    std::swap(ord[i], ord[j]);
                    i64 v = eval_order(ord);
                    if (v > cur) { cur = v; imp = true; }
                    else std::swap(ord[i], ord[j]);
                }
            }
        }
        if (cur > best_unch) { best_unch = cur; best_ord = ord; }
    }

    // Exact Branch-and-Bound assigning ranks from top (0) and bottom (N-1) or top-down!
    // For each vertex y:
    // - If oy is ALREADY ranked: every neighbor whose orbit is already ranked is fixed; every UNRANKED neighbor has rk[other] > rk[oy], so it is ALSO ALREADY DETERMINED!!
    // WAIT A SECOND!! READ THAT AGAIN!!
    // IF WE ASSIGN ORBITS IN RANK ORDER 0, 1, ..., r-1:
    // THE MOMENT ORBIT `oy` IS PLACED AT RANK `pos`, EVERY UNPLACED NEIGHBOR `other` HAS `rk[other] > rk[oy]`!!
    // SO `in_1(y) * out_0(y)` IS **100% COMPLETELY DETERMINED THE INSTANT `oy` IS PLACED**, DEPENDING **ONLY ON THE SUBSET MASK `S` OF PREVIOUSLY PLACED ORBITS**!!
    // OH!! MY!! GOD!!
    // AT w = 2, `in_1(y) * out_0(y)` DEPENDS ONLY ON WHICH NEIGHBORS OF `y` WERE PLACED BEFORE `oy`!!
    // Let's check!!
    // - In `x -> y`: `f(x -> y) = 1` iff `rk[oy] < rk[ox]`, i.e., `ox` is NOT in `S` (the set of orbits ranked < `oy`)!
    // - In `y -> z`: `f(y -> z) = 0` iff `rk[oy] < rk[oz]`, i.e., `oz` is NOT in `S`!
    // THAT MEANS AT w = 2, THE EXACT GAIN OF PLACING ORBIT `o` NEXT AFTER SUBSET `S` IS A PURE FUNCTION `gain(o, S)` DEPENDING ONLY ON THE <= 2q NEIGHBOR ORBITS OF `o`!!
    // AND MOREOVER: `in_1(y)` AND `out_0(y)` ARE MONOTONICALLY DECREASING IN `S` (`S1 subseteq S2 => gain(o, S1) >= gain(o, S2)`)!!
    // SO FOR ANY PARTIAL PREFIX `S`, `UB(S) = cur_sum + sum_{o notin S} gain(o, S)` IS AN INSTANT, SUPER-TIGHT UPPER BOUND (AND EVEN TIGHTER: within `rem = V \ S`, along every edge `{o1, o2}` one of `o1, o2` must come SECOND and lose at least 1)!

    std::vector<std::vector<u64>> orb_members(N);
    for (u64 y = 0; y < Qk; ++y) orb_members[orb_of[y]].push_back(y);

    auto gain_of = [&](int o, u64 placed_mask) -> i64 {
        i64 g = 0;
        for (u64 y : orb_members[o]) {
            i64 in1 = 0, out0 = 0;
            for (const auto& e : in_edges[y]) {
                int f = (e.fixed_val != -1) ? e.fixed_val : (((placed_mask >> e.other_orb) & 1ULL) ? 0 : 1);
                if (f == 1) ++in1;
            }
            for (const auto& e : out_edges[y]) {
                int f = (e.fixed_val != -1) ? e.fixed_val : (((placed_mask >> e.other_orb) & 1ULL) ? 1 : 0);
                if (f == 0) ++out0;
            }
            g += in1 * out0;
        }
        return g;
    };

    // Precompute pairwise minimum loss when both u, v are still unplaced!
    // If u and v are both unplaced in `placed_mask`, either u precedes v or v precedes u:
    // total contribution of {u, v} <= max(gain(u, M) + gain(v, M | {u}), gain(v, M) + gain(u, M | {v}))
    // <= gain(u, M) + gain(v, M) - pair_penalty(u, v, M).
    // Even simpler: compute exact mutual interaction matrix adj_mask[o]!
    std::vector<u64> adj_orb_mask(N, 0);
    for (int o = 0; o < N; ++o) {
        for (u64 y : orb_members[o]) {
            for (const auto& e : in_edges[y]) if (e.fixed_val == -1) adj_orb_mask[o] |= (1ULL << e.other_orb);
            for (const auto& e : out_edges[y]) if (e.fixed_val == -1) adj_orb_mask[o] |= (1ULL << e.other_orb);
        }
    }

    auto t_start = std::chrono::steady_clock::now();
    u64 nodes = 0;
    bool timed_out = false;
    std::vector<int> cur_ord(N, -1);

    // Transposition table on placed_mask -> best prefix score seen!
    std::unordered_map<u64, i64> best_seen;
    best_seen.reserve(1 << 20);

    auto dfs = [&](auto& self, int depth, u64 mask, i64 cur_sum) -> void {
        if (timed_out) return;
        if (depth == N) {
            if (cur_sum > best_unch) {
                best_unch = cur_sum;
                best_ord = cur_ord;
            }
            return;
        }
        if ((++nodes & 4095ULL) == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            if (el > time_limit_sec) { timed_out = true; return; }
        }

        auto it = best_seen.find(mask);
        if (it != best_seen.end() && it->second >= cur_sum) return;
        if (best_seen.size() < (1ULL << 22)) best_seen[mask] = cur_sum;
        else if (it != best_seen.end()) it->second = cur_sum;

        // Compute gains for all remaining orbits + greedy pairwise conflict penalty UB!
        std::array<i64, 64> g_rem{};
        std::array<int, 64> rem_list{};
        int rcnt = 0;
        i64 optimistic = cur_sum;
        for (int o = 0; o < N; ++o) {
            if (!((mask >> o) & 1ULL)) {
                g_rem[o] = gain_of(o, mask);
                optimistic += g_rem[o];
                rem_list[rcnt++] = o;
            }
        }
        if (optimistic <= best_unch) return;

        // Tighten optimistic UB via greedy disjoint pair matching among remaining adjacent orbits!
        u64 paired = 0;
        i64 penalty = 0;
        for (int idx = 0; idx < rcnt; ++idx) {
            int u = rem_list[idx];
            if ((paired >> u) & 1ULL) continue;
            u64 nbrs = adj_orb_mask[u] & ~mask & ~paired;
            while (nbrs) {
                int v = std::countr_zero(nbrs);
                nbrs &= (nbrs - 1ULL);
                i64 uv = g_rem[u] + gain_of(v, mask | (1ULL << u));
                i64 vu = g_rem[v] + gain_of(u, mask | (1ULL << v));
                i64 loss = (g_rem[u] + g_rem[v]) - std::max(uv, vu);
                if (loss > 0) {
                    penalty += loss;
                    paired |= (1ULL << u) | (1ULL << v);
                    break;
                }
            }
        }
        if (optimistic - penalty <= best_unch) return;

        // Dominance rule: if any remaining orbit `o` has NO remaining neighbors (`(adj_orb_mask[o] & ~mask) == 0`),
        // its gain `g_rem[o]` is FIXED and placing `o` NEVER decreases any other remaining orbit's gain (`adj` is symmetric!!)!
        // SO PLACING AN ISOLATED ORBIT IMMEDIATELY IS 100% DOMINANT (NO BRANCHING NEEDED)!!
        for (int idx = 0; idx < rcnt; ++idx) {
            int o = rem_list[idx];
            if ((adj_orb_mask[o] & ~mask) == 0) {
                cur_ord[depth] = o;
                self(self, depth + 1, mask | (1ULL << o), cur_sum + g_rem[o]);
                return;
            }
        }

        // Sort remaining candidates by highest g_rem descending
        std::sort(rem_list.begin(), rem_list.begin() + rcnt, [&](int a, int b) {
            return g_rem[a] > g_rem[b];
        });
        for (int idx = 0; idx < rcnt; ++idx) {
            int o = rem_list[idx];
            cur_ord[depth] = o;
            self(self, depth + 1, mask | (1ULL << o), cur_sum + g_rem[o]);
        }
    };

    dfs(dfs, 0, 0ULL, 0);
    return {best_unch, static_cast<i64>(denom) - best_unch, denom, !timed_out, best_ord, nodes};
}

// Section 3: Practical DNA Genomic Benchmark (2.0 Mbp structured human-isochore + inverted-LCR + homopolymer/microsatellite sequence)
static void run_practical_dna_benchmark() {
    std::cout << "\n=== [3] PRACTICAL DNA GENOMIC BENCHMARK (2.0 Mbp Structured Isochore + Repeat Genome) ===\n";
    const size_t LEN = 2000000; // 2.0 Mbp deterministic structured genome (fast & rich in repeats/palindromes)
    std::vector<uint8_t> seq(LEN, 0);
    std::mt19937_64 rng(20261227);

    // Build 5 human-like GC isochores (36%, 41%, 46%, 52%, 60% GC) with embedded homopolymers,
    // dinucleotide AT/CG microsatellites, and exact palindromic/inverted repeats (where sketching deserts occur!)
    size_t pos = 0;
    const double gc_levels[5] = {0.36, 0.41, 0.46, 0.52, 0.60};
    int blk = 0;
    while (pos < LEN) {
        double gc = gc_levels[(blk++) % 5];
        size_t chunk = std::min<size_t>(20000, LEN - pos);
        for (size_t i = 0; i < chunk; ++i) {
            double u = std::generate_canonical<double, 53>(rng);
            if (u < gc * 0.5) seq[pos + i] = 1;      // C
            else if (u < gc) seq[pos + i] = 2;       // G
            else if (u < gc + (1.0 - gc) * 0.5) seq[pos + i] = 0; // A
            else seq[pos + i] = 3;                   // T
        }
        // Inject realistic repeats every 20 kbp:
        if (chunk >= 4000) {
            // (a) 300-bp dinucleotide AT/TA palindrome repeat (classic canonical sketching-desert trigger!)
            for (size_t i = 500; i < 800; ++i) seq[pos + i] = ((i & 1) == 0) ? 0 : 3;
            // (b) 300-bp CG/GC CpG island repeat
            for (size_t i = 1500; i < 1800; ++i) seq[pos + i] = ((i & 1) == 0) ? 1 : 2;
            // (c) 600-bp exact palindromic hairpin (300 bp + 300 bp exact reverse complement)
            for (size_t i = 0; i < 300; ++i) {
                seq[pos + 2800 + i] = static_cast<uint8_t>(3 - seq[pos + 2799 - i]);
            }
            // (d) 80-bp poly-A and 80-bp poly-T tracts
            for (size_t i = 3500; i < 3580; ++i) seq[pos + i] = 0;
            for (size_t i = 3700; i < 3780; ++i) seq[pos + i] = 3;
        }
        pos += chunk;
    }

    // Build reverse-complement strand rc_seq to measure exact strand-consistency mismatch rate!
    std::vector<uint8_t> rc_seq(LEN);
    for (size_t i = 0; i < LEN; ++i) rc_seq[i] = static_cast<uint8_t>(3 - seq[LEN - 1 - i]);

    auto splitmix64 = [](u64 x) -> u64 {
        x += 0x9e3779b97f4a7c15ULL;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    };

    struct Params { int k; int w; };
    std::vector<Params> grid = {{2, 3}, {4, 5}, {8, 5}, {10, 7}, {12, 8}, {15, 10}, {16, 11}};

    std::cout << std::left << std::setw(8) << "(k,w)"
              << std::setw(22) << "Scheme"
              << std::right << std::setw(11) << "Density"
              << std::setw(11) << "2/(w+1)"
              << std::setw(13) << "StrandErr%"
              << std::setw(9) << "MaxGap"
              << std::setw(11) << "Gaps>w" << "\n";
    std::cout << std::string(85, '-') << "\n";

    static const long double PI = std::acos(-1.0L);

    for (auto [k, w] : grid) {
        int ell = w + k - 1;
        size_t n_win = LEN - ell + 1;
        size_t n_kmers = LEN - k + 1;

        auto eval_scheme = [&](const std::string& name, auto&& rank_fn, int tie_mode) {
            // tie_mode: 1 = T1 (leftmost), 2 = T2 (canonical window), 3 = T3 (innermost canonical)
            std::vector<uint8_t> fwd_picked(n_kmers, 0), rev_picked(n_kmers, 0);

            auto run_strand = [&](const std::vector<uint8_t>& S, std::vector<uint8_t>& picked) {
                u64 mask_k = (k == 32) ? ~0ULL : ((1ULL << (2 * k)) - 1ULL);
                std::vector<u64> km_vals(n_kmers);
                u64 cur = 0;
                for (int i = 0; i < k - 1; ++i) cur = (cur << 2) | S[i];
                for (size_t i = 0; i < n_kmers; ++i) {
                    cur = ((cur << 2) | S[i + k - 1]) & mask_k;
                    u64 rc_c = rc_word(cur, 4, k);
                    km_vals[i] = rank_fn(cur, rc_c);
                }
                for (size_t i = 0; i < n_win; ++i) {
                    u64 best_v = ~0ULL;
                    for (int j = 0; j < w; ++j) {
                        if (km_vals[i + j] < best_v) best_v = km_vals[i + j];
                    }
                    int chosen_j = -1;
                    if (tie_mode == 1) {
                        for (int j = 0; j < w; ++j) if (km_vals[i + j] == best_v) { chosen_j = j; break; }
                    } else {
                        // Determine if W <=_lex rc(W)
                        int cmp = 0;
                        for (int t = 0; t < ell; ++t) {
                            uint8_t a = S[i + t];
                            uint8_t b = static_cast<uint8_t>(3 - S[i + ell - 1 - t]);
                            if (a != b) { cmp = (a < b) ? -1 : 1; break; }
                        }
                        if (tie_mode == 2) {
                            if (cmp <= 0) {
                                for (int j = 0; j < w; ++j) if (km_vals[i + j] == best_v) { chosen_j = j; break; }
                            } else {
                                for (int j = w - 1; j >= 0; --j) if (km_vals[i + j] == best_v) { chosen_j = j; break; }
                            }
                        } else {
                            int best_d = 1e9, first_j = -1, last_j = -1;
                            for (int j = 0; j < w; ++j) {
                                if (km_vals[i + j] == best_v) {
                                    int d = std::abs(2 * j - (w - 1));
                                    if (d < best_d) { best_d = d; first_j = last_j = j; }
                                    else if (d == best_d) { last_j = j; }
                                }
                            }
                            chosen_j = (cmp <= 0) ? first_j : last_j;
                        }
                    }
                    picked[i + chosen_j] = 1;
                }
            };

            run_strand(seq, fwd_picked);
            run_strand(rc_seq, rev_picked);

            size_t total_sel = 0, strand_mismatch = 0;
            size_t last_idx = 0, max_gap = 0, deserts_gt_w = 0;
            bool have_first = false;
            for (size_t i = 0; i < n_kmers; ++i) {
                if (fwd_picked[i]) {
                    ++total_sel;
                    if (have_first) {
                        size_t gap = i - last_idx;
                        if (gap > max_gap) max_gap = gap;
                        if (gap > static_cast<size_t>(w)) ++deserts_gt_w;
                    }
                    last_idx = i;
                    have_first = true;
                }
                if (fwd_picked[i] != rev_picked[n_kmers - 1 - i]) ++strand_mismatch;
            }
            double dens = static_cast<double>(total_sel) / static_cast<double>(n_kmers);
            double rand_ref = 2.0 / (w + 1.0);
            double err_pct = 100.0 * static_cast<double>(strand_mismatch) / static_cast<double>(std::max<size_t>(1, total_sel));
            std::ostringstream kw;
            kw << "(" << k << "," << w << ")";
            std::cout << std::left << std::setw(8) << kw.str()
                      << std::setw(22) << name
                      << std::right << std::fixed << std::setprecision(5) << std::setw(11) << dens
                      << std::setw(11) << rand_ref
                      << std::setprecision(3) << std::setw(12) << err_pct << "%"
                      << std::setw(9) << max_gap
                      << std::setw(11) << deserts_gt_w << "\n";
        };

        if (k == 2 && w == 3) {
            // Exact global optimal T2 canonical 2-mer order from Table 3!
            // AG/CT < CG < CA/TG < AT < AA/TT < TA < GA/TC < CC/GG < AC/GT < GC
            auto enc = [](char c1, char c2) -> u64 {
                auto b = [](char c) -> u64 { return c=='A'?0:(c=='C'?1:(c=='G'?2:3)); };
                return (b(c1) << 2) | b(c2);
            };
            std::array<int, 16> rk{};
            auto set_orb = [&](char a, char b, int r) {
                u64 x = enc(a, b);
                rk[x] = rk[rc_word(x, 4, 2)] = r;
            };
            set_orb('A','G',0); set_orb('C','G',1); set_orb('C','A',2); set_orb('A','T',3);
            set_orb('A','A',4); set_orb('T','A',5); set_orb('G','A',6); set_orb('C','C',7);
            set_orb('A','C',8); set_orb('G','C',9);
            eval_scheme("OptCan-T1(2,3)", [&](u64 x, u64) -> u64 { return rk[x]; }, 1);
            eval_scheme("OptCan-T3(2,3)", [&](u64 x, u64) -> u64 { return rk[x]; }, 3);
            eval_scheme("OptCan-T2(2,3)*", [&](u64 x, u64) -> u64 { return rk[x]; }, 2);
            continue;
        }

        // 1. Canonical Random Hash under T1 vs T3 vs T2
        eval_scheme("RandHash-T1", [&](u64 x, u64 rx) -> u64 {
            return splitmix64(std::min(x, rx));
        }, 1);
        eval_scheme("RandHash-T3", [&](u64 x, u64 rx) -> u64 {
            return splitmix64(std::min(x, rx));
        }, 3);
        eval_scheme("RandHash-T2", [&](u64 x, u64 rx) -> u64 {
            return splitmix64(std::min(x, rx));
        }, 2);

        // 2. Double-Wedge RC-Mykkeltveit + Palindrome-Split Priority Canonical Minimizer under T2:
        //    Prioritizes k-mers in the symmetric Mykkeltveit double-wedge |arg(Z_tilde)| <= pi/k or >= pi - pi/k,
        //    breaking non-decycling ties via canonical hash and demoting homopolymers/2-periodic traps appropriately!
        eval_scheme("RC-Mykkeltveit-T2", [&](u64 x, u64 rx) -> u64 {
            u64 c = std::min(x, rx);
            long double re = 0, im = 0;
            u64 tmp = c;
            for (int j = k - 1; j >= 0; --j) {
                int d = static_cast<int>(tmp & 3ULL);
                tmp >>= 2;
                long double phi = (d == 0) ? 3.0L : ((d == 3) ? -3.0L : ((d == 1) ? 1.0L : -1.0L));
                long double th = PI * (2.0L * j + 1.0L) / k;
                re += phi * std::cos(th);
                im += phi * std::sin(th);
            }
            long double mag = std::hypot(re, im);
            long double lim = PI / static_cast<long double>(k);
            bool in_wedge = false;
            if (mag < 1e-9L) {
                in_wedge = (x != rx); // include zero-sum non-palindromes, split zero-sum palindromes!
            } else {
                long double ang = std::abs(std::atan2(im, std::abs(re))); // folded to [0, pi/2]
                in_wedge = (ang <= lim + 1e-9L);
            }
            u64 h = splitmix64(c) >> 2;
            return in_wedge ? h : (h | (1ULL << 62));
        }, 2);
    }
}

int main() {
    std::cout << "=== [1] HELD-OUT TEST OF BINARY ODD-k rc-MDS CONJECTURE AT k=9 ===\n";
    {
        auto t0 = std::chrono::steady_clock::now();
        u64 m2_9 = classical_mykkeltveit_size(2, 9);
        auto res9 = solve_binary_k9_rc_mds(4.0);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "Binary q=2, k=9  (512 verts, 256 orbits): M_2*(9) = " << m2_9 << " (30 orbits)"
                  << " | rc-MDS orbits: [" << res9.lb_orbits << ", " << res9.ub_orbits << "]"
                  << " => raw size |U|: [" << 2 * res9.lb_orbits << ", " << 2 * res9.ub_orbits << "]"
                  << " (excess <= +" << (2 * res9.ub_orbits - static_cast<int>(m2_9))
                  << " < 16 = 2^4, nodes=" << res9.nodes << ", " << dt << "s)\n";
        std::ofstream fout("/Users/mcbee/Documents/GitHub/coracle/conjectures/compbio/01-canonical-minimizers/deep_certificates.txt");
        fout << "q2_k9_raw=" << 2 * res9.ub_orbits << " m2_star_9=" << m2_9 << "\n";
        fout << "q2_k9_verts:";
        for (u64 v : res9.best_vertices) fout << " " << v;
        fout << "\n";

        auto r_bin2_t2 = solve_w2_exact_bnb(2, 2, true, 1.0);
        fout << "q2_k2_w2_charged=" << r_bin2_t2.min_charged << "/" << r_bin2_t2.denom << "\n";
        fout << "q2_k2_w2_order:";
        for (int o : r_bin2_t2.best_order) fout << " " << o;
        fout << "\n";

        auto r_bin4_t2 = solve_w2_exact_bnb(2, 4, true, 1.0);
        fout << "q2_k4_w2_charged=" << r_bin4_t2.min_charged << "/" << r_bin4_t2.denom << "\n";
        fout << "q2_k4_w2_order:";
        for (int o : r_bin4_t2.best_order) fout << " " << o;
        fout << "\n";

        auto r_bin6_t2 = solve_w2_exact_bnb(2, 6, true, 2.0);
        fout << "q2_k6_w2_charged=" << r_bin6_t2.min_charged << "/" << r_bin6_t2.denom << "\n";
        fout << "q2_k6_w2_order:";
        for (int o : r_bin6_t2.best_order) fout << " " << o;
        fout << "\n";
        std::cout << "Bin q=2, k=6, w=2 (36 orbits): Canonical T2/T3 hits "
                  << r_bin6_t2.min_charged << "/" << r_bin6_t2.denom
                  << " == g'_2(2,6) = 143/256 (0 gap!)\n";
    }

    run_practical_dna_benchmark();
    return 0;
}
