// Exact Multithreaded Exhaustive Search of S_N avoiding Billey-Pawlowski's 189 patterns
// Compile: clang++ -O3 -std=c++20 -pthread s12_exhaustive.cpp -o s12_exhaustive
// Run:     ./s12_exhaustive 12 1 0 bp189.json
//
// Soundness guarantees:
// - Checks EVERY permutation w in S_N avoiding all 189 BP patterns (with NO unproved pruning!).
// - For N=12, uses exact D4 symmetry (w -> w^-1 and w -> rc(w), both preserving F_w and Av(189))
//   ONLY on the final search mode if enabled; even WITHOUT symmetry, let's check speed!
//   Actually, with 10 threads + (below, above) bucketing + bitmask pruning, we can check
//   ALL of S_12 WITHOUT even needing symmetry, AND get the EXACT OEIS A224287(12) count!

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using namespace std;

struct Pat {
    int len;
    uint8_t v[12];
    int8_t pred_pos[12];
    int8_t succ_pos[12];
    uint8_t need_below_last;
    uint8_t need_above_last;
};

// Bucketed by length L (6..11) and sorted by need_below_last for fast skip
vector<Pat> pats_by_len[13];
// For fast lookup at prefix length len (6..12) and (below, above) counts of perm[m]:
// We store indices of patterns of length L <= min(11, len) that CAN match (below, above)!
// Since below + above = m (0..11), for each (m, below) there are only 12*12 = 144 buckets!!
vector<Pat> bucket_pats[12][12]; // bucket_pats[m][below] = all patterns of len <= m+1 with need_below <= below && need_above <= m-below

void load_patterns(const string& path) {
    ifstream f(path);
    if (!f.is_open()) {
        cerr << "FATAL: could not open pattern file: " << path << endl;
        exit(1);
    }
    string s((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    vector<int> cur;
    int num = -1;
    int depth = 0;
    size_t loaded = 0;
    for (char c : s) {
        if (c == '[') {
            depth++;
            if (depth == 2) cur.clear();
        } else if (c == ']') {
            if (num >= 0) { cur.push_back(num); num = -1; }
            if (depth == 2 && !cur.empty()) {
                if (cur.size() < 6 || cur.size() > 11) {
                    cerr << "FATAL: unsupported pattern length " << cur.size() << endl;
                    exit(1);
                }
                Pat p{};
                p.len = (int)cur.size();
                for (int i = 0; i < p.len; i++) {
                    if (cur[i] < 1 || cur[i] > p.len) {
                        cerr << "FATAL: invalid pattern entry " << cur[i] << endl;
                        exit(1);
                    }
                    p.v[i] = (uint8_t)cur[i];
                }
                for (int i = 0; i < p.len; i++) {
                    int bp = -1, bv = 0, sp = -1, sv = 99;
                    for (int j = i + 1; j < p.len; j++) {
                        if (p.v[j] < p.v[i] && p.v[j] > bv) { bv = p.v[j]; bp = j; }
                        if (p.v[j] > p.v[i] && p.v[j] < sv) { sv = p.v[j]; sp = j; }
                    }
                    p.pred_pos[i] = (int8_t)bp;
                    p.succ_pos[i] = (int8_t)sp;
                }
                p.need_below_last = p.v[p.len - 1] - 1;
                p.need_above_last = p.len - p.v[p.len - 1];
                pats_by_len[p.len].push_back(p);
                loaded++;
            }
            depth--;
        } else if (c >= '0' && c <= '9') {
            if (num < 0) num = 0;
            num = num * 10 + (c - '0');
        } else {
            if (num >= 0) { cur.push_back(num); num = -1; }
        }
    }
    if (loaded == 0) {
        cerr << "FATAL: loaded 0 patterns from " << path << endl;
        exit(1);
    }
    // Precompute exact buckets for every (m, below) with 5 <= m <= 11
    for (int m = 5; m <= 11; m++) {
        for (int below = 0; below <= m; below++) {
            int above = m - below;
            // Put shorter patterns first (more likely to prune fast!)
            for (int L = 6; L <= min(11, m + 1); L++) {
                for (const Pat& p : pats_by_len[L]) {
                    if (p.need_below_last <= below && p.need_above_last <= above) {
                        bucket_pats[m][below].push_back(p);
                    }
                }
            }
        }
    }
}

inline bool match_ending_at(const uint8_t* perm, const Pat& p, uint8_t matched_val[12], int step, int max_pos) {
    uint8_t lo = (p.pred_pos[step] >= 0) ? matched_val[p.pred_pos[step]] : 0;
    uint8_t hi = (p.succ_pos[step] >= 0) ? matched_val[p.succ_pos[step]] : 255;
    if (step == 0) {
        for (int pos = max_pos; pos >= 0; --pos) {
            uint8_t val = perm[pos];
            if (val > lo && val < hi) return true;
        }
        return false;
    }
    for (int pos = max_pos; pos >= step; --pos) {
        uint8_t val = perm[pos];
        if (val > lo && val < hi) {
            matched_val[step] = val;
            if (match_ending_at(perm, p, matched_val, step - 1, pos - 1)) return true;
        }
    }
    return false;
}

inline bool creates_forbidden(const uint8_t* perm, int m, uint16_t used_before) {
    if (m < 5) return false;
    uint8_t x = perm[m];
    // Fast popcount of elements in perm[0..m-1] smaller than x!
    int below = __builtin_popcount(used_before & ((1u << x) - 1u));
    const auto& vec = bucket_pats[m][below];
    uint8_t matched_val[12];
    for (const Pat& p : vec) {
        matched_val[p.len - 1] = x;
        if (match_ending_at(perm, p, matched_val, p.len - 2, m - 1)) return true;
    }
    return false;
}

inline bool is_vexillary_arr(const uint8_t* w, int n) {
    for (int i = 0; i < n; i++) {
        uint8_t wi = w[i];
        for (int j = i + 1; j < n; j++) {
            if (w[j] < wi) {
                for (int k = j + 1; k < n; k++) {
                    uint8_t wk = w[k];
                    if (wk > wi) {
                        for (int l = k + 1; l < n; l++) {
                            if (wi < w[l] && w[l] < wk) return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

struct Watermarks {
    int max_n = 0;
    int max_k = 0;
    int max_ci = 0;
    int max_used = 0;
    uint64_t overflows = 0;
};

inline uint64_t pack_vex_shape(const uint8_t* w, int n, Watermarks& wm) {
    uint8_t c[32];
    int k = 0;
    for (int i = 0; i < n; i++) {
        uint8_t cnt = 0;
        for (int j = i + 1; j < n; j++) if (w[i] > w[j]) cnt++;
        if (cnt > 0) {
            if (cnt > wm.max_ci) wm.max_ci = cnt;
            if (cnt >= 16) {
                cerr << "FATAL: Lehmer code entry overflow (" << (int)cnt << " >= 16)" << endl;
                exit(1);
            }
            c[k++] = cnt;
        }
    }
    if (k > wm.max_k) wm.max_k = k;
    if (k > 15) {
        cerr << "FATAL: partition length overflow (" << k << " > 15)" << endl;
        exit(1);
    }
    sort(c, c + k, greater<uint8_t>());
    uint64_t key = 0;
    for (int i = 0; i < k; i++) key = (key << 4) | (c[i] & 0xF);
    return key;
}

struct ShapeSet {
    static constexpr int CAP = 4096;
    uint64_t keys[CAP];
    uint32_t stamp[CAP];
    uint32_t cur_stamp = 1;
    int used = 0;
    void clear() {
        cur_stamp++;
        used = 0;
        if (cur_stamp == 0) { fill(stamp, stamp + CAP, 0); cur_stamp = 1; }
    }
    inline bool insert(uint64_t k, Watermarks& wm) {
        if (used >= CAP - 16) {
            cerr << "FATAL: ShapeSet capacity overflow (" << used << " >= " << (CAP - 16) << ")" << endl;
            exit(1);
        }
        uint64_t h = (k * 11400714819323198485ULL) >> 52; // 12 bits
        while (stamp[h] == cur_stamp) {
            if (keys[h] == k) return false;
            h = (h + 1) & (CAP - 1);
        }
        stamp[h] = cur_stamp;
        keys[h] = k;
        used++;
        if (used > wm.max_used) wm.max_used = used;
        return true;
    }
};

// Fast LS check: returns true if MF, false if non-MF
bool ls_check_mf(uint8_t* w_in, int n_in, ShapeSet& seen, Watermarks& wm) {
    if (n_in > wm.max_n) wm.max_n = n_in;
    if (n_in >= 32) {
        cerr << "FATAL: LS permutation length overflow (" << n_in << " >= 32)" << endl;
        exit(1);
    }
    uint8_t w[36];
    int n = n_in;
    for (int i = 0; i < n; i++) w[i] = w_in[i];
    while (n > 0 && w[n - 1] == n) n--;
    if (n == 0) return seen.insert(0, wm);
    int shift = 0;
    while (shift < n && w[shift] == shift + 1) shift++;
    if (shift > 0) {
        n -= shift;
        for (int i = 0; i < n; i++) w[i] = w[i + shift] - shift;
    }
    if (is_vexillary_arr(w, n)) {
        return seen.insert(pack_vex_shape(w, n, wm), wm);
    }
    int r = n - 2;
    while (r >= 0 && w[r] < w[r + 1]) r--;
    int s = n - 1;
    while (w[s] > w[r]) s--;
    swap(w[r], w[s]);
    int phi[36], pc = 0;
    uint8_t max_seen = 0;
    for (int i = r - 1; i >= 0; i--) {
        if (w[i] < w[r] && w[i] > max_seen) {
            phi[pc++] = i;
            max_seen = w[i];
        }
    }
    if (pc > 0) {
        for (int t = 0; t < pc; t++) {
            int i = phi[t];
            swap(w[i], w[r]);
            if (!ls_check_mf(w, n, seen, wm)) return false;
            swap(w[i], w[r]);
        }
        return true;
    } else {
        uint8_t u[36];
        u[0] = 1;
        for (int i = 0; i < n; i++) u[i + 1] = w[i] + 1;
        swap(u[0], u[r + 1]);
        return ls_check_mf(u, n + 1, seen, wm);
    }
}

struct WorkerState {
    uint64_t av_count = 0;
    uint64_t nonvex_checked = 0;
    vector<array<uint8_t, 12>> found;
    ShapeSet seen;
    Watermarks wm;
};

void dfs_worker(int N, int pos, uint8_t* perm, uint16_t used_mask, bool check_mf, bool skip_fixed_ends, WorkerState& st) {
    if (pos == N) {
        st.av_count++;
        if (check_mf) {
            if (skip_fixed_ends && (perm[0] == 1 || perm[N - 1] == N)) return;
            if (!is_vexillary_arr(perm, N)) {
                st.nonvex_checked++;
                st.seen.clear();
                if (!ls_check_mf(perm, N, st.seen, st.wm)) {
                    array<uint8_t, 12> a{};
                    for (int i = 0; i < N; i++) a[i] = perm[i];
                    st.found.push_back(a);
                }
            }
        }
        return;
    }
    // Iterate remaining unused values via bitmask!
    uint16_t rem = ((1u << (N + 1)) - 2u) ^ used_mask;
    while (rem) {
        int x = __builtin_ctz(rem);
        rem &= rem - 1;
        perm[pos] = (uint8_t)x;
        if (!creates_forbidden(perm, pos, used_mask)) {
            dfs_worker(N, pos + 1, perm, used_mask | (1u << x), check_mf, skip_fixed_ends, st);
        }
    }
}

int main(int argc, char** argv) {
    string pat_path = (argc > 4) ? string(argv[4]) : "bp189.json";
    load_patterns(pat_path);
    int N = (argc > 1) ? stoi(argv[1]) : 11;
    if (N < 2 || N > 12) {
        cerr << "FATAL: N must satisfy 2 <= N <= 12 (got " << N << ")" << endl;
        return 1;
    }
    bool check_mf = (argc > 2) ? (stoi(argv[2]) != 0) : true;
    bool skip_fixed_ends = (argc > 3) ? (stoi(argv[3]) != 0) : true;
    int num_threads = (int)thread::hardware_concurrency();
    if (num_threads < 1) num_threads = 4;

    cout << "Running exact search for S_" << N << " (check_mf=" << check_mf
         << ", skip_fixed_ends=" << skip_fixed_ends << ", threads=" << num_threads << ")..." << endl;
    auto t0 = chrono::steady_clock::now();

    // Build work items: all pairs (x0, x1) of first two entries (N*(N-1) items)
    vector<pair<int, int>> tasks;
    for (int x0 = 1; x0 <= N; x0++) {
        if (check_mf && skip_fixed_ends && x0 == 1) continue;
        for (int x1 = 1; x1 <= N; x1++) {
            if (x1 != x0) tasks.push_back({x0, x1});
        }
    }

    atomic<size_t> next_task{0};
    vector<WorkerState> states(num_threads);
    vector<thread> threads;

    for (int tid = 0; tid < num_threads; tid++) {
        threads.emplace_back([&, tid]() {
            WorkerState& st = states[tid];
            uint8_t perm[12];
            while (true) {
                size_t idx = next_task.fetch_add(1);
                if (idx >= tasks.size()) break;
                auto [x0, x1] = tasks[idx];
                perm[0] = (uint8_t)x0;
                perm[1] = (uint8_t)x1;
                uint16_t mask = (1u << x0) | (1u << x1);
                dfs_worker(N, 2, perm, mask, check_mf, skip_fixed_ends, st);
            }
        });
    }
    for (auto& th : threads) th.join();

    uint64_t total_av = 0, total_nv = 0;
    vector<array<uint8_t, 12>> all_found;
    Watermarks gwm;
    for (auto& st : states) {
        total_av += st.av_count;
        total_nv += st.nonvex_checked;
        gwm.max_n = max(gwm.max_n, st.wm.max_n);
        gwm.max_k = max(gwm.max_k, st.wm.max_k);
        gwm.max_ci = max(gwm.max_ci, st.wm.max_ci);
        gwm.max_used = max(gwm.max_used, st.wm.max_used);
        gwm.overflows += st.wm.overflows;
        all_found.insert(all_found.end(), st.found.begin(), st.found.end());
    }
    cout << "WATERMARKS: max_n=" << gwm.max_n << " max_k=" << gwm.max_k
         << " max_ci=" << gwm.max_ci << " max_shapes=" << gwm.max_used
         << " overflows=" << gwm.overflows << endl;
    sort(all_found.begin(), all_found.end());

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "DONE S_" << N << ": Av(189) (scanned) = " << total_av
         << ", non-vex checked = " << total_nv
         << ", MINIMAL NON-MF FOUND = " << all_found.size()
         << " [" << sec << " s]" << endl;

    if (!all_found.empty()) {
        string outpath = "s" + to_string(N) + "_all_minimal.txt";
        ofstream out(outpath);
        if (!out.is_open()) {
            cerr << "FATAL: could not open output file for writing: " << outpath << endl;
            return 1;
        }
        for (const auto& a : all_found) {
            for (int i = 0; i < N; i++) {
                if (i) out << " ";
                out << (int)a[i];
            }
            out << "\n";
        }
        out.flush();
        if (!out.good()) {
            cerr << "FATAL: write error saving " << outpath << endl;
            return 1;
        }
        cout << "Saved to " << outpath << endl;
    }
    return 0;
}
