/*
 * multiprobe_solver.cpp
 *
 * Exact C++20 Constructive Solver for Problem #2:
 *   Bounded-Length Multi-Probe & Biochemically Constrained Double-Stranded
 *   k-mer Library Design (Provably Optimal Replacement for ShortCAKE).
 *
 * Implements:
 *   1. Generalized Online Symmetric Hierholzer Halving (supporting fixed vertices
 *      rc(w) == w at odd k under even-degree parity, palindrome doubling at even k,
 *      and N virtual return edge pairs for N-probe endpoint absorption).
 *   2. Exact Simultaneous-Tree Primal-Dual Edmonds Weighted Blossom (MWPM across
 *      all cardinalities K = 1..N_0 in a single run, seeded by sparse MCMF flow
 *      decomposition + KNN BFS and certified to 100% global optimality via exact
 *      symmetrized LP dual potentials).
 *   3. Fast O(M) Modulo-W & Max-Length-W rc-Eulerian Trail Splicer (eliminating
 *      chunking slack via direct Bad x Bad congruential merges and zero-cost
 *      locked-trail remainder teleportation).
 *   4. Built-in FIPS 180-4 SHA-256 and bit-exact internal k-mer/motif verification,
 *      exporting JSON summaries and actual DNA/binary probe libraries to ./output/.
 *
 * Compile:
 *   /usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra multiprobe_solver.cpp -o /tmp/multiprobe_solver
 */

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

/* ===================== 1. Built-in SHA-256 (FIPS 180-4) ===================== */
struct Sha256 {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;

    static inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

    void init() {
        h[0] = 0x6a09e667U; h[1] = 0xbb67ae85U; h[2] = 0x3c6ef372U; h[3] = 0xa54ff53aU;
        h[4] = 0x510e527fU; h[5] = 0x9b05688cU; h[6] = 0x1f83d9abU; h[7] = 0x5be0cd19U;
        total_len = 0;
        buf_len = 0;
    }

    void block(const uint8_t b[64]) {
        static constexpr uint32_t K[64] = {
            0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
            0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
            0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
            0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
            0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
            0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
            0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
            0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
        };
        uint32_t w[64];
        for (int i = 0; i < 16; i++) {
            w[i] = ((uint32_t)b[4*i] << 24) | ((uint32_t)b[4*i+1] << 16) |
                   ((uint32_t)b[4*i+2] << 8) | (uint32_t)b[4*i+3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], bb=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1; d = c; c = bb; bb = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=bb; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }

    void update(const uint8_t *data, size_t len) {
        total_len += len;
        if (buf_len > 0) {
            size_t take = min(64 - buf_len, len);
            memcpy(buf + buf_len, data, take);
            buf_len += take; data += take; len -= take;
            if (buf_len == 64) { block(buf); buf_len = 0; }
        }
        while (len >= 64) { block(data); data += 64; len -= 64; }
        if (len > 0) { memcpy(buf, data, len); buf_len = len; }
    }

    string final_hex() {
        uint64_t bits = total_len * 8ULL;
        uint8_t pad[72];
        size_t pad_len = (buf_len < 56) ? (56 - buf_len) : (120 - buf_len);
        memset(pad, 0, pad_len);
        pad[0] = 0x80;
        uint8_t len_be[8];
        for (int i = 0; i < 8; i++) len_be[7 - i] = (uint8_t)(bits >> (8 * i));
        update(pad, pad_len);
        memcpy(buf + buf_len, len_be, 8);
        buf_len += 8;
        block(buf);
        char hex[65];
        for (int i = 0; i < 8; i++) snprintf(hex + 8 * i, 9, "%08x", h[i]);
        hex[64] = '\0';
        return string(hex);
    }
};

/* ===================== 2. Fast Reverse-Complement Helpers ===================== */
static constexpr char DNA_CHARS[4] = {'A', 'C', 'G', 'T'};
static constexpr char BIN_CHARS[2] = {'0', '1'};

static inline uint64_t rc_word_slow(uint64_t x, int len, int q) {
    int shift = (q == 4) ? 2 : 1;
    uint64_t mask = (uint64_t)(q - 1);
    uint64_t r = 0;
    for (int i = 0; i < len; i++) {
        r = (r << shift) | (mask - (x & mask));
        x >>= shift;
    }
    return r;
}

struct FastRC {
    int q, shift, h1, h2, sh1, sh2;
    uint32_t mask2;
    vector<uint32_t> t1, t2;

    void init(int q_, int k) {
        q = q_;
        shift = (q == 4) ? 2 : 1;
        h1 = k / 2;
        h2 = k - h1;
        sh1 = h1 * shift;
        sh2 = h2 * shift;
        mask2 = (1U << sh2) - 1U;
        t1.resize(1U << sh1);
        t2.resize(1U << sh2);
        for (uint32_t x = 0; x < t1.size(); x++) t1[x] = (uint32_t)rc_word_slow(x, h1, q);
        for (uint32_t x = 0; x < t2.size(); x++) t2[x] = (uint32_t)rc_word_slow(x, h2, q);
    }

    inline uint32_t rc_k(uint32_t e) const {
        return (t2[e & mask2] << sh1) | t1[e >> sh2];
    }
};

/* ===================== 3. Min-Cost Max-Flow (Potentials) ===================== */
struct MCMF {
    struct Edge { int to, rev, cap, cost; };
    int n;
    vector<vector<Edge>> g;
    vector<int64_t> pot;
    MCMF(int n_) : n(n_), g(n_), pot(n_, 0) {}
    void add_edge(int u, int v, int cap, int cost) {
        g[u].push_back({v, (int)g[v].size(), cap, cost});
        g[v].push_back({u, (int)g[u].size() - 1, 0, -cost});
    }
    pair<int64_t, int64_t> solve(int s, int t, int maxf) {
        vector<int64_t> dist(n);
        vector<int> pv(n), pe(n);
        int64_t flow = 0, cost = 0;
        const int64_t INF = (1LL << 60);
        vector<vector<int>> buckets(64);
        while (flow < maxf) {
            fill(dist.begin(), dist.end(), INF);
            dist[s] = 0;
            for (auto &b : buckets) b.clear();
            buckets[0].push_back(s);
            int max_d = 0;
            bool reached = false;
            for (int d = 0; d <= max_d && !reached; d++) {
                while (d < (int)buckets.size() && !buckets[d].empty()) {
                    int u = buckets[d].back();
                    buckets[d].pop_back();
                    if (d != dist[u]) continue;
                    if (u == t) { reached = true; break; }
                    for (int ei = 0; ei < (int)g[u].size(); ei++) {
                        const auto &e = g[u][ei];
                        if (e.cap <= 0) continue;
                        int64_t nd = d + e.cost + pot[u] - pot[e.to];
                        if (nd < dist[e.to]) {
                            dist[e.to] = nd;
                            pv[e.to] = u;
                            pe[e.to] = ei;
                            if (nd >= (int64_t)buckets.size()) buckets.resize(nd + 32);
                            buckets[nd].push_back(e.to);
                            if (nd > max_d) max_d = (int)nd;
                        }
                    }
                }
            }
            if (dist[t] == INF) break;
            for (int i = 0; i < n; i++) pot[i] += min(dist[i], dist[t]);
            int addf = maxf - (int)flow;
            for (int v = t; v != s; v = pv[v]) addf = min(addf, g[pv[v]][pe[v]].cap);
            for (int v = t; v != s; v = pv[v]) {
                auto &e = g[pv[v]][pe[v]];
                e.cap -= addf;
                g[v][e.rev].cap += addf;
            }
            flow += addf;
            cost += (int64_t)addf * pot[t];
        }
        return {flow, cost};
    }
};

/* ===================== 4. Exact Primal-Dual Weighted Blossom ===================== */
struct WeightedBlossom {
    struct Edge { int u, v; int64_t w; };
    int n, max_b;
    vector<Edge> edges;
    vector<vector<int>> adj;
    vector<int> endpoint;
    vector<int> mate, in_blossom, b_parent, b_base, label, label_end;
    vector<vector<int>> b_childs, b_endps;
    vector<int64_t> dual;

    WeightedBlossom(int n_) : n(n_), max_b(2 * n_), adj(n_) {}

    void add_edge(int u, int v, int64_t w) {
        if (u == v) return;
        int id = (int)edges.size();
        edges.push_back({u, v, w});
        endpoint.push_back(u);
        endpoint.push_back(v);
        adj[u].push_back(id);
        adj[v].push_back(id);
    }

    inline int64_t slack(int eid) const {
        const auto &e = edges[eid];
        return dual[e.u] + dual[e.v] - 2 * e.w;
    }

    void get_leaves(int b, vector<int> &out) const {
        if (b < n) out.push_back(b);
        else for (int ch : b_childs[b]) get_leaves(ch, out);
    }

    vector<int64_t> solve_up_to(int k_target) {
        int m = (int)edges.size();
        int64_t max_w = 0;
        for (const auto &e : edges) max_w = max(max_w, e.w);

        mate.assign(n, -1);
        in_blossom.resize(n);
        iota(in_blossom.begin(), in_blossom.end(), 0);
        b_parent.assign(max_b, -1);
        b_base.assign(max_b, -1);
        for (int i = 0; i < n; i++) b_base[i] = i;
        b_childs.assign(max_b, {});
        b_endps.assign(max_b, {});
        dual.assign(max_b, 0);
        for (int i = 0; i < n; i++) dual[i] = max_w;

        vector<int> free_blossoms;
        for (int b = max_b - 1; b >= n; b--) free_blossoms.push_back(b);

        label.assign(max_b, 0);
        for (int b = n; b < max_b; b++) label[b] = -1;
        label_end.assign(max_b, -1);
        vector<char> allowed_edge(m, 0);
        vector<int> queue_s, s_verts;

        auto update_in_blossom = [&](int b, int top_b) {
            vector<int> lvs;
            get_leaves(b, lvs);
            for (int x : lvs) in_blossom[x] = top_b;
        };

        function<void(int, int, int)> assign_label = [&](int w, int t, int p) {
            int b = in_blossom[w];
            assert(label[b] == 0);
            label[b] = t;
            label_end[b] = p;
            if (t == 1) {
                vector<int> lvs;
                get_leaves(b, lvs);
                for (int x : lvs) { queue_s.push_back(x); s_verts.push_back(x); }
            } else {
                int base = b_base[b];
                int mp = mate[base];
                assert(mp != -1 && endpoint[mp ^ 1] == base);
                assign_label(endpoint[mp], 1, mp);
            }
        };

        vector<int> scan_mark(max_b, 0);
        int scan_tok = 1;
        auto scan_blossom = [&](int v, int w) -> int {
            scan_tok++;
            int p1 = v, p2 = w;
            while (p1 != -1 || p2 != -1) {
                if (p1 != -1) {
                    int b = in_blossom[p1];
                    if (scan_mark[b] == scan_tok) return b;
                    scan_mark[b] = scan_tok;
                    int le = label_end[b];
                    if (le == -1) p1 = -1;
                    else {
                        int tb = in_blossom[endpoint[le ^ 1]];
                        p1 = endpoint[label_end[tb] ^ 1];
                    }
                }
                swap(p1, p2);
            }
            return -1;
        };

        auto add_blossom = [&](int base_b, int eid) {
            int u = edges[eid].u, v = edges[eid].v;
            int bb = free_blossoms.back();
            free_blossoms.pop_back();
            b_base[bb] = b_base[base_b];
            b_parent[bb] = -1;
            b_parent[base_b] = bb;
            b_childs[bb].clear();
            b_endps[bb].clear();
            dual[bb] = 0;

            vector<int> p1_b, p1_ep, p2_b, p2_ep;
            for (int cb = in_blossom[u]; cb != base_b; ) {
                p1_b.push_back(cb); b_parent[cb] = bb;
                int le = label_end[cb]; p1_ep.push_back(le);
                cb = in_blossom[endpoint[le ^ 1]];
            }
            for (int cb = in_blossom[v]; cb != base_b; ) {
                p2_b.push_back(cb); b_parent[cb] = bb;
                int le = label_end[cb]; p2_ep.push_back(le ^ 1);
                cb = in_blossom[endpoint[le ^ 1]];
            }
            b_childs[bb].push_back(base_b);
            for (int i = (int)p1_b.size() - 1; i >= 0; i--) b_childs[bb].push_back(p1_b[i]);
            for (int x : p2_b) b_childs[bb].push_back(x);

            for (int i = (int)p1_ep.size() - 1; i >= 0; i--) b_endps[bb].push_back(p1_ep[i]);
            b_endps[bb].push_back(2 * eid + 1);
            for (int x : p2_ep) b_endps[bb].push_back(x);

            label[bb] = 1;
            label_end[bb] = label_end[base_b];

            for (int ch : b_childs[bb]) {
                if (label[ch] == 2) {
                    vector<int> lvs;
                    get_leaves(ch, lvs);
                    for (int x : lvs) { queue_s.push_back(x); s_verts.push_back(x); }
                }
            }
            update_in_blossom(bb, bb);
        };

        function<void(int, bool)> expand_blossom = [&](int b, bool endstage) {
            for (int ch : b_childs[b]) {
                b_parent[ch] = -1;
                if (ch >= n && endstage && dual[ch] == 0) expand_blossom(ch, true);
                else update_in_blossom(ch, ch);
            }
            if (!endstage && label[b] == 2) {
                int entry_child = in_blossom[endpoint[label_end[b]]];
                int sz = (int)b_childs[b].size();
                int j = 0;
                while (j < sz && b_childs[b][j] != entry_child) j++;
                for (int ch : b_childs[b]) { label[ch] = 0; label_end[ch] = -1; }
                int jstep = (j & 1) ? 1 : (sz - 1);
                int endptrick = (j & 1) ? 0 : 1;
                int p = label_end[b];
                int idx = j;
                while (idx != 0) {
                    int p1 = (idx + jstep) % sz;
                    int unm_arc = (endptrick == 0) ? b_endps[b][p1] : (b_endps[b][(p1 + sz - 1) % sz] ^ 1);
                    allowed_edge[unm_arc >> 1] = 1;
                    assign_label(endpoint[p], 2, p);
                    p = unm_arc;
                    idx = (p1 + jstep) % sz;
                }
                int ch0 = b_childs[b][0];
                label[ch0] = 2;
                label_end[ch0] = p;
                for (int ch : b_childs[b]) {
                    if (label[ch] == 0) {
                        vector<int> lvs;
                        get_leaves(ch, lvs);
                        for (int x : lvs) {
                            for (int e_idx : adj[x]) {
                                int y = (edges[e_idx].u == x) ? edges[e_idx].v : edges[e_idx].u;
                                if (label[in_blossom[y]] == 1 && slack(e_idx) <= 0) {
                                    allowed_edge[e_idx] = 1;
                                    queue_s.push_back(y);
                                }
                            }
                        }
                    }
                }
            }
            label[b] = -1;
            label_end[b] = -1;
            b_childs[b].clear();
            b_endps[b].clear();
            b_base[b] = -1;
            free_blossoms.push_back(b);
        };

        function<void(int, int)> augment_blossom = [&](int b, int v) {
            int t = v;
            while (b_parent[t] != b) t = b_parent[t];
            if (t >= n) augment_blossom(t, v);
            int sz = (int)b_childs[b].size();
            int i = 0;
            while (i < sz && b_childs[b][i] != t) i++;
            if (i != 0) {
                int jstep = (i & 1) ? 1 : (sz - 1);
                int endptrick = (i & 1) ? 0 : 1;
                int idx = i;
                while (idx != 0) {
                    int nxt = (idx + jstep) % sz;
                    int nxt2 = (nxt + jstep) % sz;
                    int arc = (endptrick == 0) ? b_endps[b][nxt] : (b_endps[b][(nxt + sz - 1) % sz] ^ 1);
                    int u1 = endpoint[arc ^ 1], u2 = endpoint[arc];
                    if (b_childs[b][nxt] >= n)  augment_blossom(b_childs[b][nxt], u1);
                    if (b_childs[b][nxt2] >= n) augment_blossom(b_childs[b][nxt2], u2);
                    mate[u1] = arc;
                    mate[u2] = arc ^ 1;
                    idx = nxt2;
                }
                vector<int> nc(sz), ne(sz);
                for (int r = 0; r < sz; r++) {
                    nc[r] = b_childs[b][(i + r) % sz];
                    ne[r] = b_endps[b][(i + r) % sz];
                }
                b_childs[b].swap(nc);
                b_endps[b].swap(ne);
            }
            b_base[b] = v;
        };

        auto augment_matching = [&](int eid) {
            int starts[2] = {edges[eid].u, edges[eid].v};
            int init_p[2] = {2 * eid, 2 * eid + 1};
            for (int side = 0; side < 2; side++) {
                int s = starts[side], p = init_p[side];
                while (true) {
                    int bs = in_blossom[s];
                    int le = label_end[bs];
                    if (bs >= n) augment_blossom(bs, s);
                    mate[s] = p ^ 1;
                    if (le == -1) break;
                    int tb = in_blossom[endpoint[le ^ 1]];
                    int tle = label_end[tb];
                    int entry_in_tb = endpoint[tle];
                    if (tb >= n) augment_blossom(tb, entry_in_tb);
                    mate[entry_in_tb] = tle ^ 1;
                    s = endpoint[tle ^ 1];
                    p = tle ^ 1;
                }
            }
        };

        vector<int64_t> history;
        history.reserve(k_target);

        for (int stage = 0; stage < k_target; stage++) {
            fill(allowed_edge.begin(), allowed_edge.end(), 0);
            queue_s.clear();
            s_verts.clear();
            for (int b = 0; b < max_b; b++) {
                if (b_parent[b] == -1 && label[b] != -1) {
                    label[b] = 0;
                    label_end[b] = -1;
                }
            }
            for (int v = 0; v < n; v++) {
                if (mate[v] == -1) {
                    int b = in_blossom[v];
                    if (b_base[b] == v && label[b] == 0) assign_label(v, 1, -1);
                }
            }

            bool augmented = false;
            while (!augmented) {
                while (!queue_s.empty() && !augmented) {
                    int v = queue_s.back();
                    queue_s.pop_back();
                    int bv = in_blossom[v];
                    if (label[bv] != 1) continue;
                    for (int eid : adj[v]) {
                        int w = (edges[eid].u == v) ? edges[eid].v : edges[eid].u;
                        int bw = in_blossom[w];
                        if (bw == bv) continue;
                        if (!allowed_edge[eid] && slack(eid) <= 0) allowed_edge[eid] = 1;
                        if (allowed_edge[eid]) {
                            if (label[bw] == 0) {
                                int arc = (edges[eid].u == v) ? (2 * eid + 1) : (2 * eid);
                                assign_label(w, 2, arc);
                            } else if (label[bw] == 1) {
                                int base_b = scan_blossom(v, w);
                                if (base_b >= 0) {
                                    add_blossom(base_b, eid);
                                    bv = in_blossom[v];
                                } else {
                                    augment_matching(eid);
                                    augmented = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                if (augmented) break;

                const int64_t INF = (1LL << 60);
                int delta_type = -1;
                int64_t delta = INF;
                int delta_blossom = -1;

                for (int u : s_verts) {
                    int bu = in_blossom[u];
                    for (int eid : adj[u]) {
                        int w = (edges[eid].u == u) ? edges[eid].v : edges[eid].u;
                        int bw = in_blossom[w];
                        if (bw == bu) continue;
                        int lw = label[bw];
                        if (lw == 0) {
                            int64_t d = slack(eid);
                            if (d < delta) { delta = d; delta_type = 2; }
                        } else if (lw == 1) {
                            int64_t d = slack(eid) / 2;
                            if (d < delta) { delta = d; delta_type = 3; }
                        }
                    }
                }
                for (int b = n; b < max_b; b++) {
                    if (b_parent[b] == -1 && label[b] == 2) {
                        int64_t d = dual[b] / 2;
                        if (d < delta) { delta = d; delta_type = 4; delta_blossom = b; }
                    }
                }
                if (delta_type == -1) break;

                for (int v = 0; v < n; v++) {
                    int tl = label[in_blossom[v]];
                    if (tl == 1) dual[v] -= delta;
                    else if (tl == 2) dual[v] += delta;
                }
                for (int b = n; b < max_b; b++) {
                    if (b_parent[b] == -1 && label[b] != -1) {
                        if (label[b] == 1) dual[b] += 2 * delta;
                        else if (label[b] == 2) dual[b] -= 2 * delta;
                    }
                }

                if (delta_type == 4) {
                    expand_blossom(delta_blossom, false);
                } else {
                    for (int u : s_verts) {
                        int bu = in_blossom[u];
                        for (int eid : adj[u]) {
                            if (!allowed_edge[eid] && slack(eid) <= 0) {
                                int w = (edges[eid].u == u) ? edges[eid].v : edges[eid].u;
                                int bw = in_blossom[w];
                                if (bw != bu && (label[bw] == 0 || label[bw] == 1)) {
                                    allowed_edge[eid] = 1;
                                    queue_s.push_back(u);
                                }
                            }
                        }
                    }
                }
            }
            if (!augmented) break;

            for (int b = n; b < max_b; b++) {
                if (b_parent[b] == -1 && label[b] == 1 && dual[b] == 0) {
                    expand_blossom(b, true);
                }
            }
            int64_t primal_2w = 0;
            for (int v = 0; v < n; v++) {
                if (mate[v] != -1) primal_2w += edges[mate[v] >> 1].w;
            }
            history.push_back(primal_2w / 2);
        }
        return history;
    }

    vector<pair<int, int>> current_matched_pairs() const {
        vector<pair<int, int>> res;
        for (int v = 0; v < n; v++) {
            if (mate[v] != -1) {
                int w = endpoint[mate[v]];
                if (v < w) res.push_back({v, w});
            }
        }
        return res;
    }
};

/* ===================== 5. Generalized Symmetric Hierholzer Halver ===================== */
/*
 * Input:
 *   - Number of vertices V (indexed 0..V-1) with vertex involution rc_v[0..V-1].
 *   - List of paired directed edges:
 *       Each pair p has forward edge (tail1, head1, edge_code1, is_virt)
 *       and twin edge    (tail2, head2, edge_code2, is_virt)
 *       satisfying tail2 == rc_v[head1] and head2 == rc_v[tail1].
 *   - Asserts exact balance in_deg == out_deg on every vertex and even out_deg on fixed vertices!
 *   - Partitions all 2 * num_pairs edges into C U iota(C) (single closed walk C of length num_pairs).
 *   - If num_virt_pairs == 0: returns 1 closed walk of length num_pairs.
 *   - If num_virt_pairs > 0: deletes the num_virt_pairs virtual edges in C and returns
 *     num_virt_pairs non-empty open trails of total length (num_pairs - num_virt_pairs).
 */
struct EdgePairInput {
    uint32_t t1, h1, code1;
    uint32_t t2, h2, code2;
    bool is_virt;
};

vector<vector<uint32_t>> run_generalized_halving(
    uint32_t V,
    const vector<uint32_t> &rc_v,
    const vector<EdgePairInput> &pairs,
    uint32_t num_virt_pairs
) {
    uint32_t E = (uint32_t)(2 * pairs.size());
    uint32_t N_half = (uint32_t)pairs.size();
    vector<uint32_t> out_cnt(V, 0), in_cnt(V, 0);
    for (const auto &p : pairs) {
        assert(p.t2 == rc_v[p.h1] && p.h2 == rc_v[p.t1]);
        out_cnt[p.t1]++; in_cnt[p.h1]++;
        out_cnt[p.t2]++; in_cnt[p.h2]++;
    }
    int64_t start_v = -1;
    for (uint32_t v = 0; v < V; v++) {
        assert(out_cnt[v] == in_cnt[v]);
        if (rc_v[v] == v) {
            assert((out_cnt[v] & 1U) == 0U);
        } else if (out_cnt[v] > 0 && start_v == -1) {
            start_v = v;
        }
    }
    if (start_v == -1) {
        for (uint32_t v = 0; v < V; v++) if (out_cnt[v] > 0) { start_v = v; break; }
    }
    assert(start_v != -1);

    // Build CSR of all 2*N_half directed edges; edge 2*i and 2*i+1 are twins before CSR sort!
    vector<uint32_t> off(V + 1, 0);
    for (uint32_t v = 0; v < V; v++) off[v + 1] = off[v] + out_cnt[v];
    vector<uint32_t> cur = off;

    vector<uint32_t> csr_head(E), csr_twin(E), csr_code(E);
    vector<uint8_t> csr_virt(E, 0);
    vector<uint32_t> pos1(N_half), pos2(N_half);

    for (uint32_t i = 0; i < N_half; i++) {
        const auto &p = pairs[i];
        uint32_t a = cur[p.t1]++;
        uint32_t b = cur[p.t2]++;
        pos1[i] = a; pos2[i] = b;
        csr_head[a] = p.h1; csr_code[a] = p.code1; csr_virt[a] = p.is_virt ? 1 : 0;
        csr_head[b] = p.h2; csr_code[b] = p.code2; csr_virt[b] = p.is_virt ? 1 : 0;
    }
    for (uint32_t i = 0; i < N_half; i++) {
        csr_twin[pos1[i]] = pos2[i];
        csr_twin[pos2[i]] = pos1[i];
    }
    pos1.clear(); pos2.clear();
    cur = off;

    vector<uint8_t> used(E, 0);
    vector<uint32_t> nxt_node(N_half, UINT32_MAX);
    vector<uint32_t> node_code(N_half, 0);
    vector<uint8_t> node_virt(N_half, 0);
    vector<uint32_t> node_at(V, UINT32_MAX);
    vector<uint32_t> stk;
    stk.reserve(V);

    auto has_out = [&](uint32_t v) -> bool {
        uint32_t &c = cur[v];
        uint32_t end = off[v + 1];
        while (c < end && used[c]) c++;
        return c < end;
    };

    auto take_out = [&](uint32_t v, uint32_t &hd, uint32_t &cd, uint8_t &vt) {
        uint32_t &c = cur[v];
        uint32_t end = off[v + 1];
        while (c < end && used[c]) c++;
        assert(c < end);
        uint32_t eid = c++;
        used[eid] = 1;
        used[csr_twin[eid]] = 1;
        hd = csr_head[eid];
        cd = csr_code[eid];
        vt = csr_virt[eid];
    };

    uint32_t node_alloc = 0;
    {
        uint32_t cv = (uint32_t)start_v;
        uint32_t first_nd = node_alloc;
        uint32_t prev_nd = UINT32_MAX;
        do {
            uint32_t hd, cd; uint8_t vt;
            take_out(cv, hd, cd, vt);
            uint32_t nd = node_alloc++;
            node_code[nd] = cd;
            node_virt[nd] = vt;
            if (prev_nd != UINT32_MAX) nxt_node[prev_nd] = nd;
            prev_nd = nd;
            if (node_at[hd] == UINT32_MAX) {
                node_at[hd] = nd;
                stk.push_back(hd);
            }
            cv = hd;
        } while (cv != (uint32_t)start_v);
        nxt_node[prev_nd] = first_nd;
    }

    while (!stk.empty()) {
        uint32_t w = stk.back();
        stk.pop_back();
        while (has_out(w)) {
            uint32_t cv = w;
            uint32_t first_nd = node_alloc;
            uint32_t prev_nd = UINT32_MAX;
            do {
                uint32_t hd, cd; uint8_t vt;
                take_out(cv, hd, cd, vt);
                uint32_t nd = node_alloc++;
                node_code[nd] = cd;
                node_virt[nd] = vt;
                if (prev_nd != UINT32_MAX) nxt_node[prev_nd] = nd;
                prev_nd = nd;
                if (node_at[hd] == UINT32_MAX) {
                    node_at[hd] = nd;
                    stk.push_back(hd);
                }
                cv = hd;
            } while (cv != w);
            uint32_t anchor = node_at[w];
            nxt_node[prev_nd] = nxt_node[anchor];
            nxt_node[anchor] = first_nd;
        }
    }
    assert(node_alloc == N_half);

    // Flatten single closed walk
    vector<uint32_t> flat_code(N_half);
    vector<uint8_t> flat_virt(N_half);
    {
        uint32_t p = 0;
        for (uint32_t i = 0; i < N_half; i++) {
            flat_code[i] = node_code[p];
            flat_virt[i] = node_virt[p];
            p = nxt_node[p];
        }
        assert(p == 0);
    }

    if (num_virt_pairs == 0) {
        return {flat_code};
    }

    vector<uint32_t> virt_pos;
    virt_pos.reserve(num_virt_pairs);
    for (uint32_t i = 0; i < N_half; i++) {
        if (flat_virt[i]) virt_pos.push_back(i);
    }
    assert(virt_pos.size() == num_virt_pairs);

    vector<vector<uint32_t>> trails(num_virt_pairs);
    uint64_t sum_len = 0;
    for (uint32_t j = 0; j < num_virt_pairs; j++) {
        uint32_t p1 = virt_pos[j];
        uint32_t p2 = virt_pos[(j + 1) % num_virt_pairs];
        uint32_t idx = (p1 + 1) % N_half;
        while (idx != p2) {
            assert(!flat_virt[idx]);
            trails[j].push_back(flat_code[idx]);
            idx = (idx + 1) % N_half;
        }
        assert(!trails[j].empty());
        sum_len += trails[j].size();
    }
    assert(sum_len == N_half - num_virt_pairs);
    return trails;
}

/* ===================== 6. Fast O(M) Modulo-W & Max-W Trail Splicer ===================== */
struct SlotTable {
    struct Entry { int32_t trail; uint32_t pos_strand; };
    uint32_t V;
    vector<array<Entry, 8>> slots;
    vector<uint8_t> cnt;
    vector<uint32_t> touched;

    void init(uint32_t V_) {
        V = V_;
        slots.resize(V);
        cnt.assign(V, 0);
        touched.reserve(min<uint32_t>(V, 1000000U));
    }

    inline void clear() {
        for (uint32_t v : touched) cnt[v] = 0;
        touched.clear();
    }

    inline void insert(uint32_t v, int32_t tr, uint32_t pos, uint8_t strand, int W_mod) {
        uint8_t c = cnt[v];
        if (c == 0) touched.push_back(v);
        if (c < 8) {
            uint32_t ps = (pos << 1) | (strand & 1U);
            if (W_mod > 0) {
                for (uint8_t i = 0; i < c; i++) {
                    if (slots[v][i].trail == tr &&
                        (slots[v][i].pos_strand & 1U) == (strand & 1U) &&
                        ((slots[v][i].pos_strand >> 1) % (uint32_t)W_mod) == (pos % (uint32_t)W_mod)) {
                        return;
                    }
                }
            }
            slots[v][c] = {tr, ps};
            cnt[v] = c + 1;
        }
    }
};

void optimize_trails_for_W(
    vector<vector<uint32_t>> &trails,
    int q,
    int k,
    int W,
    int64_t target_probes,
    const FastRC &frc,
    SlotTable &st
) {
    int shift = (q == 4) ? 2 : 1;
    uint32_t vmask = (1U << ((k - 1) * shift)) - 1U;
    auto tail_e = [&](uint32_t e) -> uint32_t { return e >> shift; };
    auto head_e = [&](uint32_t e) -> uint32_t { return e & vmask; };
    auto rc_seg = [&](const vector<uint32_t> &seg) -> vector<uint32_t> {
        vector<uint32_t> r(seg.size());
        size_t sz = seg.size();
        for (size_t i = 0; i < sz; i++) r[i] = frc.rc_k(seg[sz - 1 - i]);
        return r;
    };

    auto count_probes = [&]() -> int64_t {
        int64_t tot = 0;
        for (const auto &s : trails) tot += ((int64_t)s.size() + W - 1) / W;
        return tot;
    };

    if (W == 1 || count_probes() <= target_probes) return;

    int n_tr = (int)trails.size();
    mt19937 rng(42 + k * 100 + W);

    auto index_trail = [&](int idx, int wmod) {
        const auto &s = trails[idx];
        st.insert(tail_e(s[0]), idx, 0, 0, wmod);
        for (uint32_t p = 0; p < (uint32_t)s.size(); p++) {
            st.insert(head_e(s[p]), idx, p + 1, 0, wmod);
        }
        auto rs = rc_seg(s);
        st.insert(tail_e(rs[0]), idx, 0, 1, wmod);
        for (uint32_t p = 0; p < (uint32_t)rs.size(); p++) {
            st.insert(head_e(rs[p]), idx, p + 1, 1, wmod);
        }
    };

    auto do_cross = [&](int i, uint32_t pi, int j, uint32_t pj, uint8_t strand_j) {
        vector<uint32_t> sj = (strand_j == 0) ? trails[j] : rc_seg(trails[j]);
        const auto &si = trails[i];
        vector<uint32_t> ni;
        ni.reserve(pi + (sj.size() - pj));
        ni.insert(ni.end(), si.begin(), si.begin() + pi);
        ni.insert(ni.end(), sj.begin() + pj, sj.end());

        vector<uint32_t> nj;
        nj.reserve(pj + (si.size() - pi));
        nj.insert(nj.end(), sj.begin(), sj.begin() + pj);
        nj.insert(nj.end(), si.begin() + pi, si.end());

        trails[i].swap(ni);
        trails[j].swap(nj);
    };

    // Mode B: Sub-threshold regime where target_probes == n_tr (we want every trail length <= W!)
    if (target_probes == n_tr) {
        for (int pass = 0; pass < 300 && count_probes() > target_probes; pass++) {
            vector<int> over, under, exact;
            for (int i = 0; i < n_tr; i++) {
                int l = (int)trails[i].size();
                if (l > W) over.push_back(i);
                else if (l < W) under.push_back(i);
                else exact.push_back(i);
            }
            if (over.empty()) break;
            shuffle(over.begin(), over.end(), rng);
            shuffle(under.begin(), under.end(), rng);

            st.clear();
            for (int j : under) index_trail(j, 0);
            vector<uint8_t> busy(n_tr, 0);
            int moves = 0;

            for (int i : over) {
                if (busy[i]) continue;
                const auto &si = trails[i];
                int li = (int)si.size();
                int best_gain = 0;
                int64_t best_var_drop = 0;
                uint32_t best_pi = 0, best_pj = 0;
                int best_j = -1;
                uint8_t best_str = 0;

                auto check_v = [&](uint32_t v, uint32_t pi) {
                    for (uint8_t sidx = 0; sidx < st.cnt[v]; sidx++) {
                        int j = st.slots[v][sidx].trail;
                        if (j == i || busy[j]) continue;
                        uint32_t pj = st.slots[v][sidx].pos_strand >> 1;
                        uint8_t str = st.slots[v][sidx].pos_strand & 1U;
                        int lj = (int)trails[j].size();
                        int nl1 = (int)pi + (lj - (int)pj);
                        int nl2 = (int)pj + (li - (int)pi);
                        if (nl1 <= 0 || nl2 <= 0) continue;
                        int old_exc = max(0, li - W) + max(0, lj - W);
                        int new_exc = max(0, nl1 - W) + max(0, nl2 - W);
                        int gain = old_exc - new_exc;
                        int64_t vdrop = (1LL*li*li + 1LL*lj*lj) - (1LL*nl1*nl1 + 1LL*nl2*nl2);
                        if (gain > best_gain || (gain == best_gain && gain >= 0 && vdrop > best_var_drop)) {
                            best_gain = gain;
                            best_var_drop = vdrop;
                            best_pi = pi; best_pj = pj; best_j = j; best_str = str;
                        }
                    }
                };
                check_v(tail_e(si[0]), 0);
                for (uint32_t p = 0; p < (uint32_t)li; p++) check_v(head_e(si[p]), p + 1);

                if (best_j != -1) {
                    do_cross(i, best_pi, best_j, best_pj, best_str);
                    busy[i] = busy[best_j] = 1;
                    moves++;
                }
            }

            if (moves == 0) {
                st.clear();
                int cap_idx = min<int>((int)exact.size(), 80);
                shuffle(exact.begin(), exact.end(), rng);
                for (int j : under) index_trail(j, 0);
                for (int r = 0; r < cap_idx; r++) index_trail(exact[r], 0);
                for (int r = 0; r < (int)over.size(); r++) index_trail(over[r], 0);
                for (int i : over) {
                    if (busy[i]) continue;
                    const auto &si = trails[i];
                    int li = (int)si.size();
                    vector<tuple<uint32_t, int, uint32_t, uint8_t>> cands;
                    auto collect_v = [&](uint32_t v, uint32_t pi) {
                        for (uint8_t sidx = 0; sidx < st.cnt[v]; sidx++) {
                            int j = st.slots[v][sidx].trail;
                            if (j == i || busy[j]) continue;
                            uint32_t pj = st.slots[v][sidx].pos_strand >> 1;
                            uint8_t str = st.slots[v][sidx].pos_strand & 1U;
                            int lj = (int)trails[j].size();
                            int nl1 = (int)pi + (lj - (int)pj);
                            int nl2 = (int)pj + (li - (int)pi);
                            if (nl1 <= 0 || nl2 <= 0) continue;
                            int old_exc = max(0, li - W) + max(0, lj - W);
                            int new_exc = max(0, nl1 - W) + max(0, nl2 - W);
                            if (new_exc <= old_exc) {
                                cands.emplace_back(pi, j, pj, str);
                            }
                        }
                    };
                    collect_v(tail_e(si[0]), 0);
                    for (uint32_t p = 0; p < (uint32_t)li; p++) collect_v(head_e(si[p]), p + 1);
                    if (!cands.empty()) {
                        auto [pi, j, pj, str] = cands[rng() % cands.size()];
                        do_cross(i, pi, j, pj, str);
                        busy[i] = busy[j] = 1;
                    }
                }
            }
        }
        return;
    }

    uint64_t total_m_edges = 0;
    for (const auto &s : trails) total_m_edges += s.size();

    // Mode A: Modulo-W Zero-Waste Splicing (target_probes > n_tr)
    int max_passes_A = (n_tr > 1000) ? 600 : 250;
    for (int pass = 0; pass < max_passes_A && count_probes() > target_probes; pass++) {
        vector<int> bad, good;
        for (int i = 0; i < n_tr; i++) {
            if ((int)(trails[i].size() % W) != 0) bad.push_back(i);
            else good.push_back(i);
        }
        if (bad.size() <= 1) break;
        shuffle(bad.begin(), bad.end(), rng);

        st.clear();
        for (int j : bad) index_trail(j, W);

        vector<uint8_t> busy(n_tr, 0);
        int locked_now = 0;

        for (int i : bad) {
            if (busy[i]) continue;
            const auto &si = trails[i];
            uint32_t li = (uint32_t)si.size();
            bool hit = false;

            auto try_v = [&](uint32_t v, uint32_t pi) -> bool {
                for (uint8_t sidx = 0; sidx < st.cnt[v]; sidx++) {
                    int j = st.slots[v][sidx].trail;
                    if (j == i || busy[j]) continue;
                    uint32_t pj = st.slots[v][sidx].pos_strand >> 1;
                    uint8_t str = st.slots[v][sidx].pos_strand & 1U;
                    uint32_t lj = (uint32_t)trails[j].size();
                    uint32_t nl1 = pi + (lj - pj);
                    uint32_t nl2 = pj + (li - pi);
                    if (nl1 == 0 || nl2 == 0) continue;
                    int old_p = (int)((li + W - 1) / W + (lj + W - 1) / W);
                    int new_p = (int)((nl1 + W - 1) / W + (nl2 + W - 1) / W);
                    if (new_p < old_p || (new_p == old_p && ((nl1 % W == 0) || (nl2 % W == 0)))) {
                        do_cross(i, pi, j, pj, str);
                        busy[i] = busy[j] = 1;
                        locked_now++;
                        return true;
                    }
                }
                return false;
            };

            if (try_v(tail_e(si[0]), 0)) hit = true;
            for (uint32_t p = 0; !hit && p < li; p++) {
                if (try_v(head_e(si[p]), p + 1)) hit = true;
            }
        }

        if (locked_now == 0) {
            st.clear();
            if (total_m_edges <= 1200000ULL) {
                shuffle(good.begin(), good.end(), rng);
                for (int gidx : good) index_trail(gidx, W);
            } else {
                sort(good.begin(), good.end(), [&](int a, int b) { return trails[a].size() > trails[b].size(); });
                int top_long = min<int>((int)good.size(), 16);
                for (int r = 0; r < top_long; r++) index_trail(good[r], W);
                if ((int)good.size() > top_long) {
                    shuffle(good.begin() + top_long, good.end(), rng);
                    int extra_g = min<int>((int)good.size() - top_long, 48);
                    for (int r = 0; r < extra_g; r++) index_trail(good[top_long + r], W);
                }
            }
            for (int j : bad) index_trail(j, W);

            for (int i : bad) {
                if (busy[i]) continue;
                const auto &si = trails[i];
                uint32_t li = (uint32_t)si.size();
                vector<tuple<uint32_t, int, uint32_t, uint8_t>> cands_zero, cands_grow;

                auto scan_v = [&](uint32_t v, uint32_t pi) {
                    for (uint8_t sidx = 0; sidx < st.cnt[v]; sidx++) {
                        int j = st.slots[v][sidx].trail;
                        if (j == i || busy[j]) continue;
                        uint32_t pj = st.slots[v][sidx].pos_strand >> 1;
                        uint8_t str = st.slots[v][sidx].pos_strand & 1U;
                        uint32_t lj = (uint32_t)trails[j].size();
                        uint32_t nl1 = pi + (lj - pj);
                        uint32_t nl2 = pj + (li - pi);
                        if (nl1 == 0 || nl2 == 0) continue;
                        int old_p = (int)((li + W - 1) / W + (lj + W - 1) / W);
                        int new_p = (int)((nl1 + W - 1) / W + (nl2 + W - 1) / W);
                        if (new_p > old_p) continue;
                        int old_z = (li % W == 0 ? 1 : 0) + (lj % W == 0 ? 1 : 0);
                        int new_z = (nl1 % W == 0 ? 1 : 0) + (nl2 % W == 0 ? 1 : 0);
                        if (new_z >= old_z) {
                            if (cands_zero.size() < 64) cands_zero.emplace_back(pi, j, pj, str);
                        } else if (min(nl1, nl2) > min(li, lj) && cands_grow.size() < 64) {
                            // Zero-probe-penalty split that expands a marooned short stub!
                            cands_grow.emplace_back(pi, j, pj, str);
                        }
                    }
                };
                scan_v(tail_e(si[0]), 0);
                for (uint32_t p = 0; p < li && cands_zero.size() < 64; p++) scan_v(head_e(si[p]), p + 1);
                const auto &pick_vec = !cands_zero.empty() ? cands_zero : cands_grow;
                if (!pick_vec.empty()) {
                    auto [pi, j, pj, str] = pick_vec[rng() % pick_vec.size()];
                    do_cross(i, pi, j, pj, str);
                    busy[i] = busy[j] = 1;
                }
            }
        }
    }
}

/* ===================== 7. Spell, Hash, Verify, and Export Probes ===================== */
struct ProbeSetStats {
    int64_t num_probes = 0;
    int64_t total_windows = 0;
    int64_t total_bp = 0;
    int max_probe_len = 0;
    int min_probe_len = 0;
    string sha256;
};

ProbeSetStats verify_and_export_probes(
    const vector<vector<uint32_t>> &trails,
    int q,
    int k,
    int L,
    const FastRC &frc,
    uint64_t expected_legal_edges,
    uint64_t expected_legal_pals,
    const vector<uint8_t> *is_legal_edge, // nullptr if unconstrained
    const string &export_path             // empty if in-memory only
) {
    int W = L - k + 1;
    int shift = (q == 4) ? 2 : 1;
    uint32_t amask = (uint32_t)(q - 1);
    uint32_t vmask = (1U << ((k - 1) * shift)) - 1U;
    const char *alph = (q == 4) ? DNA_CHARS : BIN_CHARS;

    uint64_t E_space = 1ULL << (k * shift);
    vector<uint64_t> seen((E_space + 63ULL) >> 6, 0ULL);
    auto get_bit = [&](uint32_t idx) -> bool { return ((seen[idx >> 6] >> (idx & 63)) & 1ULL) != 0; };
    auto set_bit = [&](uint32_t idx) { seen[idx >> 6] |= (1ULL << (idx & 63)); };

    uint64_t cov_edges = 0, cov_pals = 0;
    ProbeSetStats st;
    st.min_probe_len = 1000000000;

    Sha256 sha;
    sha.init();
    ofstream ofs;
    if (!export_path.empty()) {
        ofs.open(export_path, ios::binary);
        assert(ofs.good());
    }

    string line_buf;
    line_buf.reserve(L + 2);

    for (const auto &tr : trails) {
        assert(!tr.empty());
        // Verify valid walk in de Bruijn graph
        for (size_t i = 0; i + 1 < tr.size(); i++) {
            assert((tr[i] & vmask) == (tr[i + 1] >> shift));
        }
        for (size_t off = 0; off < tr.size(); off += (size_t)W) {
            size_t wlen = min<size_t>((size_t)W, tr.size() - off);
            int plen = (int)wlen + k - 1;
            assert(plen >= k && plen <= L);
            st.num_probes++;
            st.total_windows += (int64_t)wlen;
            st.total_bp += plen;
            st.max_probe_len = max(st.max_probe_len, plen);
            st.min_probe_len = min(st.min_probe_len, plen);

            line_buf.clear();
            uint32_t first_e = tr[off];
            for (int j = k - 1; j >= 1; j--) {
                line_buf.push_back(alph[(first_e >> (j * shift)) & amask]);
            }
            for (size_t j = 0; j < wlen; j++) {
                uint32_t e = tr[off + j];
                if (is_legal_edge) assert((*is_legal_edge)[e]);
                line_buf.push_back(alph[e & amask]);
                if (!get_bit(e)) {
                    uint32_t re = frc.rc_k(e);
                    if (is_legal_edge) assert((*is_legal_edge)[re]);
                    set_bit(e);
                    if (re == e) { cov_edges++; cov_pals++; }
                    else { cov_edges += 2; set_bit(re); }
                }
            }
            line_buf.push_back('\n');
            sha.update(reinterpret_cast<const uint8_t *>(line_buf.data()), line_buf.size());
            if (!export_path.empty()) ofs.write(line_buf.data(), (streamsize)line_buf.size());
        }
    }

    assert(cov_edges == expected_legal_edges);
    assert(cov_pals == expected_legal_pals);
    st.sha256 = sha.final_hex();
    return st;
}

string verify_and_export_circular(
    const vector<uint32_t> &cycle_edges,
    int q,
    int k,
    const FastRC &frc,
    uint64_t expected_legal_edges,
    uint64_t expected_legal_pals,
    const vector<uint8_t> *is_legal_edge,
    const string &export_path
) {
    int shift = (q == 4) ? 2 : 1;
    uint32_t amask = (uint32_t)(q - 1);
    uint32_t vmask = (1U << ((k - 1) * shift)) - 1U;
    const char *alph = (q == 4) ? DNA_CHARS : BIN_CHARS;

    size_t N = cycle_edges.size();
    assert(N > 0);
    uint64_t E_space = 1ULL << (k * shift);
    vector<uint64_t> seen((E_space + 63ULL) >> 6, 0ULL);
    auto get_bit = [&](uint32_t idx) -> bool { return ((seen[idx >> 6] >> (idx & 63)) & 1ULL) != 0; };
    auto set_bit = [&](uint32_t idx) { seen[idx >> 6] |= (1ULL << (idx & 63)); };

    uint64_t cov_e = 0, cov_p = 0;
    string seq;
    seq.reserve(N + 1);
    for (size_t i = 0; i < N; i++) {
        uint32_t e = cycle_edges[i];
        uint32_t enxt = cycle_edges[(i + 1) % N];
        assert((e & vmask) == (enxt >> shift));
        if (is_legal_edge) assert((*is_legal_edge)[e]);
        seq.push_back(alph[e & amask]);
        if (!get_bit(e)) {
            uint32_t re = frc.rc_k(e);
            set_bit(e);
            if (re == e) { cov_e++; cov_p++; }
            else { cov_e += 2; set_bit(re); }
        }
    }
    assert(cov_e == expected_legal_edges && cov_p == expected_legal_pals);
    seq.push_back('\n');
    Sha256 sha;
    sha.init();
    sha.update(reinterpret_cast<const uint8_t *>(seq.data()), seq.size());
    if (!export_path.empty()) {
        ofstream ofs(export_path, ios::binary);
        ofs.write(seq.data(), (streamsize)seq.size());
    }
    return sha.final_hex();
}

/* ===================== 8. Unified Graph + Blossom Flow Builder ===================== */
struct SubgraphInstance {
    int q, k;
    uint32_t V_full, E_full;
    FastRC frc;
    vector<uint8_t> is_legal_edge;
    vector<uint32_t> rc_v_full;

    uint32_t n_act;
    vector<int32_t> vid;
    vector<uint32_t> inv_vid;
    vector<int> rc_act;
    vector<vector<pair<int, uint32_t>>> adj_e; // (next_act_id, full_edge_code)

    uint64_t legal_edges = 0;
    uint64_t legal_pals = 0;
    int64_t M_F = 0;
    int64_t I_F = 0;
    int64_t F_odd = 0;
    int64_t N0 = 0;

    vector<int> tok_u; // active vertex id for each of the 2*N0 tokens
    vector<EdgePairInput> base_H0_pairs;
};

SubgraphInstance build_instance(int q, int k, const vector<string> &motifs) {
    SubgraphInstance inst;
    inst.q = q; inst.k = k;
    int shift = (q == 4) ? 2 : 1;
    inst.V_full = 1U << ((k - 1) * shift);
    inst.E_full = 1U << (k * shift);
    uint32_t vmask = inst.V_full - 1U;
    inst.frc.init(q, k);

    inst.rc_v_full.resize(inst.V_full);
    for (uint32_t v = 0; v < inst.V_full; v++) {
        inst.rc_v_full[v] = (uint32_t)rc_word_slow(v, k - 1, q);
    }

    inst.is_legal_edge.assign(inst.E_full, 1);
    if (!motifs.empty()) {
        assert(q == 4);
        vector<string> states = {""};
        for (const auto &m : motifs)
            for (size_t j = 1; j <= m.size(); j++) states.push_back(m.substr(0, j));
        sort(states.begin(), states.end(), [](const string &a, const string &b) {
            return a.size() != b.size() ? a.size() < b.size() : a < b;
        });
        states.erase(unique(states.begin(), states.end()), states.end());
        auto find_st = [&](const string &s) -> int {
            for (size_t i = 0; i < states.size(); i++) if (states[i] == s) return (int)i;
            return -1;
        };
        int nst = (int)states.size();
        vector<bool> bad(nst, false);
        for (int i = 0; i < nst; i++)
            for (const auto &m : motifs)
                if (states[i].find(m) != string::npos) bad[i] = true;

        vector<array<int, 4>> trans(nst);
        for (int i = 0; i < nst; i++) {
            if (bad[i]) trans[i] = {i, i, i, i};
            else {
                for (int b = 0; b < 4; b++) {
                    string ns = states[i] + DNA_CHARS[b];
                    while (find_st(ns) == -1) ns.erase(0, 1);
                    trans[i][b] = find_st(ns);
                }
            }
        }
        vector<int> st_v = {0};
        for (int step = 0; step < k - 1; step++) {
            vector<int> nxt(st_v.size() * 4);
            for (size_t x = 0; x < st_v.size(); x++)
                for (int b = 0; b < 4; b++) nxt[(x << 2) | b] = trans[st_v[x]][b];
            st_v.swap(nxt);
        }
        for (uint32_t u = 0; u < inst.V_full; u++) {
            for (uint32_t b = 0; b < 4; b++) {
                uint32_t e = (u << 2) | b;
                if (bad[st_v[u]] || bad[trans[st_v[u]][b]]) inst.is_legal_edge[e] = 0;
            }
        }
    }

    vector<int> in_d(inst.V_full, 0), out_d(inst.V_full, 0), in_p(inst.V_full, 0), out_p(inst.V_full, 0);
    for (uint32_t e = 0; e < inst.E_full; e++) {
        if (!inst.is_legal_edge[e]) continue;
        uint32_t re = inst.frc.rc_k(e);
        assert(inst.is_legal_edge[re]);
        uint32_t u = e >> shift, v = e & vmask;
        out_d[u]++; in_d[v]++;
        inst.legal_edges++;
        if (re == e) {
            inst.legal_pals++;
            out_p[u]++; in_p[v]++;
            inst.base_H0_pairs.push_back({u, v, e, u, v, e, false});
        } else if (e < re) {
            inst.base_H0_pairs.push_back({u, v, e, re >> shift, re & vmask, re, false});
        }
    }

    inst.M_F = (int64_t)(inst.legal_edges + inst.legal_pals) / 2;
    assert((int64_t)inst.base_H0_pairs.size() == inst.M_F);

    inst.vid.assign(inst.V_full, -1);
    for (uint32_t u = 0; u < inst.V_full; u++) {
        if (in_d[u] + out_d[u] > 0) {
            inst.vid[u] = (int32_t)inst.inv_vid.size();
            inst.inv_vid.push_back(u);
        }
    }
    inst.n_act = (uint32_t)inst.inv_vid.size();
    inst.rc_act.resize(inst.n_act);
    inst.adj_e.resize(inst.n_act);

    int64_t l1 = 0;
    for (uint32_t i = 0; i < inst.n_act; i++) {
        uint32_t u = inst.inv_vid[i];
        inst.rc_act[i] = inst.vid[inst.rc_v_full[u]];
        for (int b = 0; b < q; b++) {
            uint32_t e = (u << shift) | (uint32_t)b;
            if (inst.is_legal_edge[e]) {
                inst.adj_e[i].push_back({inst.vid[e & vmask], e});
            }
        }
        int bu = (in_d[u] + in_p[u]) - (out_d[u] + out_p[u]);
        l1 += abs(bu);
        for (int c = 0; c < bu; c++) inst.tok_u.push_back((int)i);
        if ((k & 1) && inst.rc_act[i] == (int)i && (out_d[u] & 1)) {
            inst.F_odd++;
            inst.tok_u.push_back((int)i);
        }
    }
    assert(l1 % 2 == 0);
    inst.I_F = l1 / 2;
    assert((inst.I_F + inst.F_odd) % 2 == 0);
    inst.N0 = (inst.I_F + inst.F_odd) / 2;
    assert((int64_t)inst.tok_u.size() == 2 * inst.N0);
    return inst;
}

struct ExactFlowSolution {
    int64_t mcmf_lb = 0;
    vector<int64_t> cost_by_K; // size N0 + 1: cost_by_K[K] = exact min cost for K = N0 - N matched pairs!
    vector<tuple<int, int, int>> certified_edges;
};

ExactFlowSolution solve_exact_blossom_flow(const SubgraphInstance &inst) {
    ExactFlowSolution sol;
    if (inst.N0 == 0) {
        sol.cost_by_K = {0};
        return sol;
    }

    int n_act = (int)inst.n_act;
    int S = n_act, T = n_act + 1;
    MCMF mcmf(n_act + 2);
    vector<int> sup_cnt(n_act, 0);
    for (int ti = 0; ti < (int)inst.tok_u.size(); ti++) {
        int i = inst.tok_u[ti];
        if (inst.rc_act[i] != i) sup_cnt[i]++;
    }
    int total_sup = 0;
    for (int i = 0; i < n_act; i++) {
        for (auto [j, /*ecode*/ _] : inst.adj_e[i]) mcmf.add_edge(i, j, 1000000, 1);
        if (sup_cnt[i] > 0) {
            mcmf.add_edge(S, i, sup_cnt[i], 0);
            mcmf.add_edge(inst.rc_act[i], T, sup_cnt[i], 0);
            total_sup += sup_cnt[i];
        }
    }
    auto [mfl, mcst] = mcmf.solve(S, T, total_sup);
    assert(mfl == total_sup);
    sol.mcmf_lb = (mcst + 1) / 2;

    vector<int64_t> pi_bar(n_act);
    for (int i = 0; i < n_act; i++) pi_bar[i] = mcmf.pot[i] - mcmf.pot[inst.rc_act[i]];

    int n_tok = (int)inst.tok_u.size();
    int N0 = (int)inst.N0;
    vector<vector<int>> src_toks(n_act), target_toks(n_act);
    for (int ti = 0; ti < n_tok; ti++) {
        src_toks[inst.tok_u[ti]].push_back(ti);
        target_toks[inst.rc_act[inst.tok_u[ti]]].push_back(ti);
    }

    const int64_t WMAX = 1000;
    vector<tuple<int, int, int>> sparse_edges;

    // 1. Seed from MCMF positive flow paths
    {
        vector<vector<pair<int, int>>> pos_f(n_act);
        vector<int> rem_sup(n_act, 0), rem_dem(n_act, 0);
        for (const auto &e : mcmf.g[S]) if (e.to < n_act) rem_sup[e.to] = mcmf.g[e.to][e.rev].cap;
        for (int i = 0; i < n_act; i++) {
            for (const auto &e : mcmf.g[i]) {
                if (e.to == T) rem_dem[i] = mcmf.g[T][e.rev].cap;
                else if (e.to < n_act && e.cost == 1) {
                    int uf = mcmf.g[e.to][e.rev].cap;
                    if (uf > 0) pos_f[i].push_back({e.to, uf});
                }
            }
        }
        vector<int> ptr(n_act, 0);
        for (int i = 0; i < n_act; i++) {
            while (rem_sup[i] > 0) {
                int cur = i, plen = 0;
                while (rem_dem[cur] == 0) {
                    while (ptr[cur] < (int)pos_f[cur].size() && pos_f[cur][ptr[cur]].second == 0) ptr[cur]++;
                    pos_f[cur][ptr[cur]].second--;
                    cur = pos_f[cur][ptr[cur]].first;
                    plen++;
                }
                rem_sup[i]--; rem_dem[cur]--;
                for (int ti : src_toks[i])
                    for (int tj : target_toks[cur])
                        if (tj != ti) sparse_edges.emplace_back(min(ti, tj), max(ti, tj), plen);
            }
        }
    }

    // 2. Hard-capped KNN BFS
    vector<int> dist_bfs(n_act, -1), vis;
    int KNN = (n_tok <= 600) ? n_tok : 14;
    for (int src = 0; src < n_act; src++) {
        if (src_toks[src].empty()) continue;
        vis.clear(); dist_bfs[src] = 0; vis.push_back(src);
        int found = 0;
        for (size_t qh = 0; qh < vis.size(); qh++) {
            int cur = vis[qh], d = dist_bfs[cur];
            if (d > 0 && !target_toks[cur].empty()) {
                found += (int)target_toks[cur].size();
                for (int ti : src_toks[src])
                    for (int tj : target_toks[cur])
                        if (tj != ti) sparse_edges.emplace_back(min(ti, tj), max(ti, tj), d);
                if (found >= KNN) break;
            }
            for (auto [nxt, _] : inst.adj_e[cur]) {
                if (dist_bfs[nxt] == -1) { dist_bfs[nxt] = d + 1; vis.push_back(nxt); }
            }
        }
        for (int x : vis) dist_bfs[x] = -1;
    }

    auto dedup = [&]() {
        sort(sparse_edges.begin(), sparse_edges.end());
        size_t w = 0;
        for (size_t i = 0; i < sparse_edges.size(); i++) {
            if (w > 0 && get<0>(sparse_edges[w-1]) == get<0>(sparse_edges[i]) &&
                get<1>(sparse_edges[w-1]) == get<1>(sparse_edges[i])) continue;
            sparse_edges[w++] = sparse_edges[i];
        }
        sparse_edges.resize(w);
    };
    dedup();

    vector<int> rdist(n_act, -1), pdist(n_act, -1), touched;
    vector<vector<int>> rbuck(128);
    auto run_rc_dijkstra = [&](int src, int max_r, const function<void(int, int)> &on_visit) {
        touched.clear();
        if (max_r >= (int)rbuck.size()) rbuck.resize(max_r + 16);
        for (int r = 0; r <= max_r; r++) rbuck[r].clear();
        rdist[src] = 0; pdist[src] = 0;
        touched.push_back(src); rbuck[0].push_back(src);
        for (int r = 0; r <= max_r; r++) {
            while (!rbuck[r].empty()) {
                int u = rbuck[r].back(); rbuck[r].pop_back();
                if (r != rdist[u]) continue;
                int pd = pdist[u];
                if (pd > 0 && !target_toks[u].empty()) on_visit(u, pd);
                for (auto [v, _] : inst.adj_e[u]) {
                    int nr = r + (int)(2 + pi_bar[u] - pi_bar[v]);
                    int npd = pd + 1;
                    if (nr <= max_r && (rdist[v] == -1 || nr < rdist[v] || (nr == rdist[v] && npd < pdist[v]))) {
                        if (rdist[v] == -1) touched.push_back(v);
                        rdist[v] = nr; pdist[v] = npd;
                        rbuck[nr].push_back(v);
                    }
                }
            }
        }
        for (int x : touched) { rdist[x] = -1; pdist[x] = -1; }
    };

    vector<int64_t> hist;
    bool global_dual_certified = false;
    for (int cg = 0; cg < 12; cg++) {
        WeightedBlossom wb(n_tok);
        for (auto [ti, tj, d] : sparse_edges) wb.add_edge(ti, tj, WMAX - d);
        hist = wb.solve_up_to(N0);
        if ((int)hist.size() < N0) {
            for (int ti = 0; ti < n_tok; ti++) {
                if (wb.mate[ti] == -1) {
                    run_rc_dijkstra(inst.tok_u[ti], 36, [&](int u, int pd) {
                        for (int tj : target_toks[u])
                            if (tj != ti) sparse_edges.emplace_back(min(ti, tj), max(ti, tj), pd);
                    });
                }
            }
            dedup();
            continue;
        }

        vector<int64_t> sigma(n_tok);
        int64_t min_s1 = (1LL << 60), min_s2 = (1LL << 60);
        for (int ti = 0; ti < n_tok; ti++) {
            sigma[ti] = wb.dual[ti] - pi_bar[inst.tok_u[ti]];
            if (sigma[ti] < min_s1) { min_s2 = min_s1; min_s1 = sigma[ti]; }
            else if (sigma[ti] < min_s2) { min_s2 = sigma[ti]; }
        }
        if (min_s1 + min_s2 >= 2 * WMAX) {
            global_dual_certified = true;
            break;
        }

        vector<tuple<int, int, int>> new_edges;
        for (int src = 0; src < n_act; src++) {
            if (src_toks[src].empty()) continue;
            int64_t min_src_sig = (1LL << 60);
            for (int ti : src_toks[src]) min_src_sig = min(min_src_sig, sigma[ti]);
            int64_t max_viol_r = 2 * WMAX - min_src_sig - min_s1 - 1;
            if (max_viol_r < 0) continue;

            run_rc_dijkstra(src, (int)max_viol_r, [&](int u, int pd) {
                for (int ti : src_toks[src]) {
                    for (int tj : target_toks[u]) {
                        if (tj != ti && wb.dual[ti] + wb.dual[tj] < 2 * (WMAX - pd)) {
                            int a = min(ti, tj), b = max(ti, tj);
                            auto it = lower_bound(sparse_edges.begin(), sparse_edges.end(), make_tuple(a, b, 0));
                            if (it == sparse_edges.end() || get<0>(*it) != a || get<1>(*it) != b) {
                                new_edges.emplace_back(a, b, pd);
                            }
                        }
                    }
                }
            });
        }
        if (new_edges.empty()) {
            global_dual_certified = true;
            break;
        }
        sparse_edges.insert(sparse_edges.end(), new_edges.begin(), new_edges.end());
        dedup();
    }
    assert((int)hist.size() == N0);
    assert(global_dual_certified);

    sol.cost_by_K.resize(N0 + 1, 0);
    for (int K = 1; K <= N0; K++) {
        sol.cost_by_K[K] = (int64_t)K * WMAX - hist[K - 1];
    }
    sol.certified_edges = std::move(sparse_edges);
    return sol;
}

// Reconstruct exact augmented EdgePairInput list at cardinality K = N0 - N (N virtual edge pairs)
vector<EdgePairInput> build_augmented_pairs_at_K(
    const SubgraphInstance &inst,
    const ExactFlowSolution &sol,
    int K_match,
    int seed = 0
) {
    int n_tok = (int)inst.tok_u.size();
    int N0 = (int)inst.N0;
    int N_virt = N0 - K_match;
    assert(K_match >= 0 && K_match <= N0);

    vector<EdgePairInput> all_pairs = inst.base_H0_pairs;
    vector<uint8_t> is_matched(n_tok, 0);
    vector<pair<int, int>> matched_pairs;

    if (K_match > 0) {
        const int64_t WMAX = 1000;
        WeightedBlossom wb(n_tok);
        for (auto [ti, tj, d] : sol.certified_edges) wb.add_edge(ti, tj, WMAX - d);
        auto h = wb.solve_up_to(K_match);
        assert((int)h.size() == K_match);
        int64_t c_got = (int64_t)K_match * WMAX - h.back();
        assert(c_got == sol.cost_by_K[K_match]);
        matched_pairs = wb.current_matched_pairs();
        assert((int)matched_pairs.size() == K_match);
        for (auto [a, b] : matched_pairs) { is_matched[a] = 1; is_matched[b] = 1; }
    }

    // Reconstruct shortest legal path in G_F for each matched token pair (a, b):
    // Remember tok_u[a] is in S+ U W_odd (meaning b_F > 0, i.e. D needs OUTGOING flow from u_a to rc(u_b))!
    int n_act = (int)inst.n_act;
    int shift = (inst.q == 4) ? 2 : 1;
    uint32_t vmask = inst.V_full - 1U;
    vector<int> pv(n_act, -1);
    vector<uint32_t> pe_code(n_act, 0);
    vector<int> vis;

    int64_t sum_d = 0;
    for (auto [ta, tb] : matched_pairs) {
        int src = inst.tok_u[ta];
        int dst = inst.rc_act[inst.tok_u[tb]];
        assert(src != dst);
        vis.clear();
        pv[src] = src;
        vis.push_back(src);
        bool found = false;
        for (size_t qh = 0; qh < vis.size() && !found; qh++) {
            int cur = vis[qh];
            for (auto [nxt, ecode] : inst.adj_e[cur]) {
                if (pv[nxt] == -1) {
                    pv[nxt] = cur;
                    pe_code[nxt] = ecode;
                    vis.push_back(nxt);
                    if (nxt == dst) { found = true; break; }
                }
            }
        }
        assert(found);
        vector<uint32_t> path_e;
        for (int cur = dst; cur != src; cur = pv[cur]) {
            path_e.push_back(pe_code[cur]);
        }
        for (int x : vis) pv[x] = -1;
        reverse(path_e.begin(), path_e.end());
        sum_d += (int64_t)path_e.size();

        for (uint32_t fe : path_e) {
            uint32_t re = inst.frc.rc_k(fe);
            all_pairs.push_back({fe >> shift, fe & vmask, fe, re >> shift, re & vmask, re, false});
        }
    }
    assert(sum_d == sol.cost_by_K[K_match]);

    // Pair remaining 2*N_virt unmatched tokens into N_virt virtual return edge pairs!
    // Remember: an unmatched token z has u = inv_vid[tok_u[z]] with b_F(u) > 0 (needs in < out in H0, i.e. in_H0 - out_H0 > 0 => needs OUTGOING virtual edge from u and INCOMING virtual edge to rc(u))!
    // WAIT: CHECK DIRECTION OF VIRTUAL EDGE FOR TOKEN u IN S+!!
    // Let's check carefully:
    //   In build_instance: `bu = (in_d[u] + in_p[u]) - (out_d[u] + out_p[u]) > 0`!
    //   So at `u`, H0 has `in_H0(u) > out_H0(u)` (excess INCOMING edges, deficit OUTGOING edges)!
    //   To balance H0 at `u`, we MUST ADD AN **OUTGOING** EDGE FROM `u` (and at `rc(u)`, where `out_H0 > in_H0`, an **INCOMING** EDGE TO `rc(u)`)!
    //   Check: for two tokens z1 (vertex u1) and z2 (vertex u2):
    //     Forward virtual edge e*: u1 -> rc(u2)  (OUTGOING from u1, INCOMING to rc(u2)!)
    //     Twin virtual edge iota(e*): u2 -> rc(u1) (OUTGOING from u2, INCOMING to rc(u1)!)
    //   Check twin relation: tail(iota(e*)) = u2 = rc(rc(u2)) = rc(head(e*)), head(iota(e*)) = rc(u1) = rc(tail(e*))!
    //   AND if z1 is in W_odd (u1 == rc(u1)): e* leaves u1, iota(e*) enters u1 => balance preserved, out_deg(u1) += 1 (flipped to EVEN)!
    vector<int> exp_toks;
    for (int ti = 0; ti < n_tok; ti++) if (!is_matched[ti]) exp_toks.push_back(ti);
    assert((int)exp_toks.size() == 2 * N_virt);
    if (seed > 0) {
        mt19937 rng_e(seed * 9973 + K_match + 17);
        shuffle(exp_toks.begin(), exp_toks.end(), rng_e);
    }
    for (int j = 0; j < N_virt; j++) {
        uint32_t u1 = inst.inv_vid[inst.tok_u[exp_toks[2 * j]]];
        uint32_t u2 = inst.inv_vid[inst.tok_u[exp_toks[2 * j + 1]]];
        uint32_t rcu1 = inst.rc_v_full[u1];
        uint32_t rcu2 = inst.rc_v_full[u2];
        all_pairs.push_back({u1, rcu2, UINT32_MAX, u2, rcu1, UINT32_MAX, true});
    }
    return all_pairs;
}

/* ===================== 9. Fast Greedy Palindrome Cost for k=12 ===================== */
uint64_t compute_greedy_pal_cost(int q, int m) {
    int k = 2 * m;
    int shift = (q == 4) ? 2 : 1;
    uint32_t npal = 1U << (m * shift);
    vector<uint64_t> pals(npal);
    for (uint32_t u = 0; u < npal; u++) {
        pals[u] = ((uint64_t)u << (m * shift)) | rc_word_slow(u, m, q);
    }
    vector<uint8_t> matched(npal, 0);
    vector<pair<uint64_t, uint32_t>> entries;
    entries.reserve(npal);
    uint64_t cost = 0;
    uint32_t npairs = 0;

    for (int s = k - 1; s >= 1; s--) {
        int rsh = (k - s) * shift;
        entries.clear();
        for (uint32_t u = 0; u < npal; u++) {
            if (!matched[u]) entries.push_back({pals[u] >> rsh, u});
        }
        if (entries.empty()) break;
        sort(entries.begin(), entries.end());
        for (size_t i = 0; i < entries.size(); i++) {
            uint32_t u = entries[i].second;
            if (matched[u]) continue;
            uint64_t want = rc_word_slow(entries[i].first, s, q);
            auto it = lower_bound(entries.begin(), entries.end(), make_pair(want, 0U));
            while (it != entries.end() && it->first == want) {
                uint32_t v = it->second;
                if (v != u && !matched[v]) {
                    matched[u] = matched[v] = 1;
                    cost += (uint64_t)(k - 1 - s);
                    npairs++;
                    break;
                }
                ++it;
            }
        }
    }
    uint32_t prev = UINT32_MAX;
    for (uint32_t u = 0; u < npal; u++) {
        if (!matched[u]) {
            if (prev == UINT32_MAX) prev = u;
            else { matched[prev] = matched[u] = 1; cost += (uint64_t)(k - 1); npairs++; prev = UINT32_MAX; }
        }
    }
    assert(npairs == npal / 2);
    return cost;
}

// Direct streaming zero-waste halving for large unconstrained even k (e.g. q=4, k=12: 16.7M edges)
vector<vector<uint32_t>> build_unconstrained_zero_waste_large(int q, int k, FastRC &frc, int seed = 0) {
    assert(k % 2 == 0);
    int m = k / 2;
    int shift = (q == 4) ? 2 : 1;
    uint32_t V = 1U << ((k - 1) * shift);
    uint32_t E_base = 1U << (k * shift);
    uint32_t vmask = V - 1U;
    uint32_t npal = 1U << (m * shift);
    frc.init(q, k);

    vector<uint32_t> rc_v(V);
    for (uint32_t v = 0; v < V; v++) rc_v[v] = (uint32_t)rc_word_slow(v, k - 1, q);

    // Identify V+ vertices (in_P = 1, out_P = 0): size q^m - q = 2*N0
    vector<int8_t> b_pal(V, 0);
    vector<EdgePairInput> pairs;
    uint64_t M_val = ((uint64_t)E_base + npal) / 2ULL;
    uint32_t N0 = (npal - (uint32_t)q) / 2U;
    pairs.reserve(M_val + N0);

    for (uint32_t e = 0; e < E_base; e++) {
        uint32_t re = frc.rc_k(e);
        uint32_t u = e >> shift, v = e & vmask;
        if (re == e) {
            b_pal[v]++;
            b_pal[u]--;
            pairs.push_back({u, v, e, u, v, e, false});
        } else if (e < re) {
            pairs.push_back({u, v, e, re >> shift, re & vmask, re, false});
        }
    }
    vector<uint32_t> v_plus;
    v_plus.reserve(2 * N0);
    for (uint32_t v = 0; v < V; v++) {
        if (b_pal[v] == 1) v_plus.push_back(v);
        else assert(b_pal[v] == 0 || b_pal[v] == -1);
    }
    assert(v_plus.size() == 2 * N0);
    if (seed > 0) {
        mt19937 rng_vp(seed * 7919 + k);
        shuffle(v_plus.begin(), v_plus.end(), rng_vp);
    }
    for (uint32_t j = 0; j < N0; j++) {
        uint32_t u1 = v_plus[2 * j], u2 = v_plus[2 * j + 1];
        pairs.push_back({u1, rc_v[u2], UINT32_MAX, u2, rc_v[u1], UINT32_MAX, true});
    }
    return run_generalized_halving(V, rc_v, pairs, N0);
}

/* ===================== 10. Main Benchmark & Verification Driver ===================== */
int main() {
    auto t_global = chrono::steady_clock::now();
    filesystem::path out_dir = "output";
    filesystem::create_directories(out_dir);

    cout << "=====================================================================\n";
    cout << "  Exact Multi-Probe & Biochemically Constrained dsDNA Library Solver\n";
    cout << "=====================================================================\n";

    // ---------------- PART A: Small-N Exact Flow Transition + Unconstrained Suite ----------------
    cout << "\n[Part A] Solving Small-N Min-Cost Flow Transitions & Unconstrained Libraries...\n";
    ostringstream uncon_json;
    uncon_json << "{\n  \"libraries\": [\n";
    bool first_uncon = true;

    ostringstream smalln_json;
    smalln_json << "{\n  \"curves\": [\n";
    bool first_curve = true;

    SlotTable slot_tbl;

    // Small-N curves + unconstrained bounded-L runs for q=2 (k=4,6,8,10,12) and q=4 (k=4,6,7,8,9,10,11,12)
    struct UnconSpec { int q; int k; bool do_small_n; bool do_bounded; };
    vector<UnconSpec> specs = {
        {2, 4,  true,  true},
        {2, 6,  true,  true},
        {2, 8,  true,  true},
        {2, 10, true,  true},
        {2, 12, true,  true},
        {4, 4,  true,  false},
        {4, 6,  true,  true},
        {4, 7,  false, true},
        {4, 8,  true,  true},
        {4, 9,  false, true},
        {4, 10, true,  true},
        {4, 11, false, true},
        {4, 12, false, true},
    };

    for (const auto &sp : specs) {
        int q = sp.q, k = sp.k;
        bool is_even = (k % 2 == 0);
        int m = k / 2;
        int shift = (q == 4) ? 2 : 1;
        uint32_t V = 1U << ((k - 1) * shift);
        uint64_t E_full = 1ULL << (k * shift);
        uint64_t P_full = is_even ? (1ULL << (m * shift)) : 0ULL;
        int64_t M_val = (int64_t)(E_full + P_full) / 2;
        int64_t I_val = is_even ? ((int64_t)P_full - q) : 0;
        int64_t N0_val = I_val / 2;

        // Solve exact Blossom curve when do_small_n is true (all k <= 10 for q=4, k <= 12 for q=2)
        SubgraphInstance inst;
        ExactFlowSolution fsol;
        int64_t circ_cost = 0;

        if (sp.do_small_n) {
            inst = build_instance(q, k, {});
            assert(inst.M_F == M_val && inst.I_F == I_val && inst.N0 == N0_val);
            fsol = solve_exact_blossom_flow(inst);
            circ_cost = fsol.cost_by_K[N0_val];
            uint64_t greedy_c = compute_greedy_pal_cost(q, m);
            assert((uint64_t)circ_cost == greedy_c);

            // Export small-N transition curve!
            if (!first_curve) smalln_json << ",\n";
            first_curve = false;
            smalln_json << "    {\n"
                        << "      \"q\": " << q << ", \"k\": " << k
                        << ", \"M\": " << M_val << ", \"I_q\": " << I_val << ", \"N0\": " << N0_val
                        << ", \"circ_cost\": " << circ_cost << ",\n"
                        << "      \"cost_by_N\": [\n";
            for (int64_t N = 0; N <= N0_val; N++) {
                int64_t K = N0_val - N;
                int64_t cN = fsol.cost_by_K[K];
                string wfile = "";
                // Construct & export actual witness probe sets for N=1, N=N0/2, N=N0 on moderate instances!
                if (N >= 1 && (N == 1 || N == max<int64_t>(1, N0_val / 2) || N == N0_val) && E_full <= 262144ULL) {
                    auto aug_pairs = build_augmented_pairs_at_K(inst, fsol, (int)K);
                    auto trs = run_generalized_halving(inst.V_full, inst.rc_v_full, aug_pairs, (uint32_t)N);
                    wfile = "output/smallN_q" + to_string(q) + "_k" + to_string(k) + "_N" + to_string(N) + ".txt";
                    verify_and_export_probes(trs, q, k, (int)(M_val + cN + k), inst.frc, E_full, P_full, nullptr, wfile);
                }
                smalln_json << "        {\"N\": " << N << ", \"cost\": " << cN
                            << ", \"total_windows\": " << (M_val + cN)
                            << ", \"total_bp\": " << (N == 0 ? (M_val + cN) : (M_val + cN + N * (k - 1)))
                            << ", \"probe_file\": \"" << wfile << "\"}"
                            << (N < N0_val ? "," : "") << "\n";
            }
            smalln_json << "      ]\n    }";
            cout << "  [Small-N] q=" << q << " k=" << k << " (N0=" << N0_val
                 << "): cost(N=0)=" << circ_cost
                 << " -> cost(N=1)=" << (N0_val >= 1 ? fsol.cost_by_K[N0_val - 1] : 0)
                 << " -> cost(N=N0/2)=" << fsol.cost_by_K[N0_val - N0_val / 2]
                 << " -> cost(N=N0)=0\n";
        } else if (is_even) {
            circ_cost = (int64_t)compute_greedy_pal_cost(q, m);
        } else {
            inst = build_instance(q, k, {});
            circ_cost = 0;
        }

        if (!sp.do_bounded) continue;

        vector<int> L_list = (q == 2)
            ? vector<int>{16, 24, 35, 36, 40, 60, 100, 150}
            : vector<int>{35, 36, 40, 60, 100, 150};

        // Precompute zero-waste base trails once per (q, k)!
        FastRC frc_local;
        frc_local.init(q, k);
        vector<vector<uint32_t>> zero_waste_trails;
        vector<uint32_t> odd_single_cycle;

        if (!is_even) {
            auto cyc = run_generalized_halving(inst.V_full, inst.rc_v_full, inst.base_H0_pairs, 0);
            odd_single_cycle = std::move(cyc[0]);
            assert((int64_t)odd_single_cycle.size() == M_val);
        } else if (sp.do_small_n) {
            auto aug0 = build_augmented_pairs_at_K(inst, fsol, 0);
            zero_waste_trails = run_generalized_halving(inst.V_full, inst.rc_v_full, aug0, (uint32_t)N0_val);
        } else {
            // q=4, k=12 fast streaming halver!
            zero_waste_trails = build_unconstrained_zero_waste_large(q, k, frc_local);
        }

        slot_tbl.init(V);

        for (int L : L_list) {
            if (L < k) continue;
            int W = L - k + 1;
            int64_t naive_lb = (M_val + W - 1) / W;
            int64_t exact_lb = naive_lb;
            int64_t c_used = 0;

            vector<vector<uint32_t>> work_trails;
            auto try_build_for_N = [&](int64_t try_N, vector<vector<uint32_t>> &out_tr) -> bool {
                for (int sd = 0; sd < 16; sd++) {
                    vector<vector<uint32_t>> cand;
                    if (!is_even) {
                        cand = {odd_single_cycle};
                    } else if (try_N >= N0_val && sd == 0 && !zero_waste_trails.empty()) {
                        cand = zero_waste_trails;
                    } else if (try_N >= N0_val && sp.do_small_n) {
                        auto aug0 = build_augmented_pairs_at_K(inst, fsol, 0, sd);
                        cand = run_generalized_halving(inst.V_full, inst.rc_v_full, aug0, (uint32_t)N0_val);
                    } else if (try_N >= N0_val) {
                        cand = (sd == 0) ? zero_waste_trails : build_unconstrained_zero_waste_large(q, k, frc_local, sd);
                    } else {
                        auto augK = build_augmented_pairs_at_K(inst, fsol, (int)(N0_val - try_N), sd);
                        cand = run_generalized_halving(inst.V_full, inst.rc_v_full, augK, (uint32_t)try_N);
                    }
                    optimize_trails_for_W(cand, q, k, W, try_N, frc_local, slot_tbl);
                    int64_t p_got = 0;
                    for (const auto &s : cand) p_got += ((int64_t)s.size() + W - 1) / W;
                    if (sd == 0) out_tr = cand;
                    if (p_got <= try_N) { out_tr = std::move(cand); return true; }
                }
                return false;
            };

            if (!is_even || naive_lb >= N0_val) {
                bool ok = try_build_for_N(exact_lb, work_trails);
                if (!ok) {
                    int64_t p_got = 0;
                    for (const auto &s : work_trails) p_got += ((int64_t)s.size() + W - 1) / W;
                    cerr << "NOTICE [Mode A] q=" << q << " k=" << k << " L=" << L << " W=" << W
                         << " exact_lb=" << exact_lb << " got=" << p_got << "\n";
                }
            } else {
                assert(sp.do_small_n);
                for (int64_t N = naive_lb; N <= N0_val; N++) {
                    int64_t cN = fsol.cost_by_K[N0_val - N];
                    if (N * W >= M_val + cN) { exact_lb = N; c_used = cN; break; }
                }
                for (int64_t try_N = exact_lb; try_N <= N0_val + 1; try_N++) {
                    c_used = (try_N >= N0_val) ? 0 : fsol.cost_by_K[N0_val - try_N];
                    if (try_build_for_N(try_N, work_trails)) {
                        if (try_N > exact_lb) {
                            cerr << "NOTICE [Mode B tight slack] q=" << q << " k=" << k << " L=" << L << " W=" << W
                                 << " flow_lb=" << exact_lb << " constructed_N=" << try_N << "\n";
                        }
                        break;
                    }
                }
            }

            string pfile = "";
            if (q == 4 && k == 10 && L == 36) {
                pfile = "output/agilent_pbm_k10_L36_probes.txt";
            } else if (q == 4 && k == 10 && L == 35) {
                pfile = "output/agilent_pbm_k10_L35_probes.txt";
            } else if (q == 4 && k == 12) {
                if (L == 150) pfile = "output/dna_k12_L150_probes.txt";
            } else {
                pfile = "output/probes_q" + to_string(q) + "_k" + to_string(k) + "_L" + to_string(L) + ".txt";
            }

            auto st = verify_and_export_probes(work_trails, q, k, L, frc_local, E_full, P_full, nullptr, pfile);
            assert(st.num_probes == exact_lb);

            int64_t sc_circ_len = M_val + circ_cost;
            int64_t sc_probes = (sc_circ_len + W - 1) / W;
            int64_t sc_total_bp = sc_circ_len + sc_probes * (k - 1);

            if (!first_uncon) uncon_json << ",\n";
            first_uncon = false;
            uncon_json << "    {"
                       << "\"q\": " << q << ", \"k\": " << k << ", \"L\": " << L << ", \"W\": " << W
                       << ", \"M\": " << M_val << ", \"I_q\": " << I_val << ", \"N0\": " << N0_val
                       << ", \"counting_lb\": " << naive_lb
                       << ", \"flow_lb\": " << exact_lb
                       << ", \"exact_lower_bound\": " << exact_lb
                       << ", \"num_probes\": " << st.num_probes
                       << ", \"excess_windows\": " << c_used
                       << ", \"total_windows\": " << st.total_windows
                       << ", \"total_bp\": " << st.total_bp
                       << ", \"shortcake_circ_cost\": " << circ_cost
                       << ", \"shortcake_probes\": " << sc_probes
                       << ", \"shortcake_total_bp\": " << sc_total_bp
                       << ", \"probes_saved_vs_shortcake\": " << (sc_probes - st.num_probes)
                       << ", \"bp_saved_vs_shortcake\": " << (sc_total_bp - st.total_bp)
                       << ", \"sha256\": \"" << st.sha256 << "\""
                       << ", \"probe_file\": \"" << pfile << "\"}";

            if (q == 4 && (L == 35 || L == 36 || L == 60 || L == 150)) {
                cout << "  [DNA q=4] k=" << setw(2) << k << " L=" << setw(3) << L << " (W=" << setw(3) << W << ")"
                     << " | P_exact=" << setw(7) << st.num_probes
                     << " vs ShortCAKE=" << setw(7) << sc_probes
                     << " (saved=" << setw(4) << (sc_probes - st.num_probes) << " probes, "
                     << setw(6) << (sc_total_bp - st.total_bp) << " bp)"
                     << " | sha256=" << st.sha256.substr(0, 12) << "...\n";
            }
        }
    }

    uncon_json << "\n  ]\n}\n";
    smalln_json << "\n  ]\n}\n";
    {
        ofstream f1(out_dir / "unconstrained_summary.json");
        f1 << uncon_json.str();
        ofstream f2(out_dir / "small_N_transition.json");
        f2 << smalln_json.str();
    }

    // ---------------- PART B: Biochemically Constrained dsDNA Suite ----------------
    cout << "\n[Part B] Solving Biochemically Constrained dsDNA Libraries (Homo4+GG & Homo5+GG, k=6..10)...\n";
    vector<pair<string, vector<string>>> csets = {
        {"Homo4+GG", {"AAAA", "CCCC", "GGGG", "TTTT", "GAATTC", "GGTCTC", "GAGACC", "CGTCTC", "GAGACG"}},
        {"Homo5+GG", {"AAAAA", "CCCCC", "GGGGG", "TTTTT", "GAATTC", "GGTCTC", "GAGACC", "CGTCTC", "GAGACG"}}
    };

    ostringstream con_json;
    con_json << "{\n  \"results\": [\n";
    bool first_con = true;

    for (const auto &[cname, motifs] : csets) {
        string ctag = (cname == "Homo4+GG") ? "homo4_gg" : "homo5_gg";
        for (int k = 6; k <= 10; k++) {
            auto t0 = chrono::steady_clock::now();
            auto inst = build_instance(4, k, motifs);
            auto fsol = solve_exact_blossom_flow(inst);

            int64_t circ_c = fsol.cost_by_K[inst.N0];
            int64_t L_circ = inst.M_F + circ_c;

            // 1. Construct & verify exact circular legal dsDNA sequence (N=0, K=N0)!
            auto circ_pairs = build_augmented_pairs_at_K(inst, fsol, (int)inst.N0);
            auto circ_walks = run_generalized_halving(inst.V_full, inst.rc_v_full, circ_pairs, 0);
            assert(circ_walks.size() == 1 && (int64_t)circ_walks[0].size() == L_circ);
            string circ_file = "output/constrained_" + ctag + "_k" + to_string(k) + "_circular.txt";
            string circ_sha = verify_and_export_circular(
                circ_walks[0], 4, k, inst.frc, inst.legal_edges, inst.legal_pals,
                &inst.is_legal_edge, circ_file
            );

            // 2. Construct & verify bounded-length legal dsDNA libraries for L in {36, 60, 150}!
            vector<vector<uint32_t>> zw_trails;
            if (inst.N0 > 0) {
                auto zw_pairs = build_augmented_pairs_at_K(inst, fsol, 0);
                zw_trails = run_generalized_halving(inst.V_full, inst.rc_v_full, zw_pairs, (uint32_t)inst.N0);
            }
            slot_tbl.init(inst.V_full);

            if (!first_con) con_json << ",\n";
            first_con = false;
            con_json << "    {\n"
                     << "      \"constraint_set\": \"" << cname << "\", \"k\": " << k
                     << ", \"legal_edges\": " << inst.legal_edges
                     << ", \"legal_pals\": " << inst.legal_pals
                     << ", \"M_F\": " << inst.M_F
                     << ", \"I_F\": " << inst.I_F
                     << ", \"F_odd\": " << inst.F_odd
                     << ", \"N0\": " << inst.N0
                     << ", \"mcmf_lp_lower_bound\": " << fsol.mcmf_lb
                     << ", \"exact_circ_cost\": " << circ_c
                     << ", \"L_circ\": " << L_circ
                     << ", \"circular_file\": \"" << circ_file << "\""
                     << ", \"circular_sha256\": \"" << circ_sha << "\",\n"
                     << "      \"bounded_libraries\": [\n";

            vector<int> c_Ls = {36, 60, 150};
            for (size_t li = 0; li < c_Ls.size(); li++) {
                int L = c_Ls[li];
                int W = L - k + 1;
                int64_t naive_lb = (inst.M_F + W - 1) / W;
                int64_t flow_lb = naive_lb;
                int64_t flow_c = 0;
                if (naive_lb < inst.N0) {
                    for (int64_t N = naive_lb; N <= inst.N0; N++) {
                        int64_t cN = fsol.cost_by_K[inst.N0 - N];
                        if (N * W >= inst.M_F + cN) { flow_lb = N; flow_c = cN; break; }
                    }
                }

                vector<vector<uint32_t>> trs;
                int64_t target_N = flow_lb;
                int64_t used_c = flow_c;
                if (target_N >= inst.N0) {
                    trs = zw_trails;
                    optimize_trails_for_W(trs, 4, k, W, target_N, inst.frc, slot_tbl);
                } else {
                    // Try exact flow_lb; if max-W balancing needs +1 probe on ultra-tight slack, increment N cleanly
                    for (int64_t try_N = flow_lb; try_N <= inst.N0; try_N++) {
                        if (try_N == inst.N0) {
                            trs = zw_trails;
                            used_c = 0;
                            optimize_trails_for_W(trs, 4, k, W, try_N, inst.frc, slot_tbl);
                            break;
                        }
                        used_c = fsol.cost_by_K[inst.N0 - try_N];
                        auto aug = build_augmented_pairs_at_K(inst, fsol, (int)(inst.N0 - try_N));
                        trs = run_generalized_halving(inst.V_full, inst.rc_v_full, aug, (uint32_t)try_N);
                        optimize_trails_for_W(trs, 4, k, W, try_N, inst.frc, slot_tbl);
                        int64_t got_p = 0;
                        for (const auto &s : trs) got_p += ((int64_t)s.size() + W - 1) / W;
                        if (got_p == try_N) { target_N = try_N; break; }
                    }
                }

                string bfile = "output/constrained_" + ctag + "_k" + to_string(k) + "_L" + to_string(L) + "_probes.txt";
                auto bst = verify_and_export_probes(
                    trs, 4, k, L, inst.frc, inst.legal_edges, inst.legal_pals,
                    &inst.is_legal_edge, bfile
                );

                int64_t circ_sliced_probes = (L_circ + W - 1) / W;
                con_json << "        {\"L\": " << L << ", \"W\": " << W
                         << ", \"counting_lb\": " << naive_lb
                         << ", \"flow_lower_bound\": " << flow_lb
                         << ", \"num_probes\": " << bst.num_probes
                         << ", \"excess_windows\": " << used_c
                         << ", \"total_windows\": " << bst.total_windows
                         << ", \"total_bp\": " << bst.total_bp
                         << ", \"circ_sliced_probes\": " << circ_sliced_probes
                         << ", \"probes_saved_vs_circ_slice\": " << (circ_sliced_probes - bst.num_probes)
                         << ", \"sha256\": \"" << bst.sha256 << "\""
                         << ", \"probe_file\": \"" << bfile << "\"}"
                         << (li + 1 < c_Ls.size() ? "," : "") << "\n";
            }
            con_json << "      ]\n    }";

            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "  [" << cname << "] k=" << setw(2) << k
                 << " | M_F=" << setw(6) << inst.M_F
                 << " N0=" << setw(4) << inst.N0 << "(F_odd=" << setw(2) << inst.F_odd << ")"
                 << " | MCMF_lb=" << setw(5) << fsol.mcmf_lb
                 << " exact_c=" << setw(5) << circ_c
                 << " L_circ=" << setw(6) << L_circ
                 << " [" << fixed << setprecision(2) << dt << "s]\n";
        }
    }
    con_json << "\n  ]\n}\n";
    {
        ofstream f3(out_dir / "constrained_summary.json");
        f3 << con_json.str();
    }

    double tot_s = chrono::duration<double>(chrono::steady_clock::now() - t_global).count();
    cout << "\nALL CONSTRUCTIONS & INTERNAL BIT-EXACT VERIFICATIONS COMPLETED IN "
         << fixed << setprecision(2) << tot_s << "s.\n";
    return 0;
}
