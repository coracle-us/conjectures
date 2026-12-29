// spaced_rc_search.cpp
// Exact & Constructive C++20 Search Engine for Double-Stranded Spaced-Seed Covering Sequences
// Compile: /usr/bin/clang++ -O3 -std=c++20 -Wall -Wextra spaced_rc_search.cpp -o /tmp/spaced_rc_search

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

static int ipow(int base, int exp) {
    int r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

struct MaskSpec {
    std::string str;
    int q = 2;
    int s = 0;
    int k = 0;
    bool is_pal = true;
    std::vector<int> act;
};

static MaskSpec parse_mask(const std::string& m, int q) {
    MaskSpec M;
    M.str = m;
    M.q = q;
    M.s = static_cast<int>(m.size());
    M.k = 0;
    M.is_pal = true;
    for (int i = 0; i < M.s; ++i) {
        if (m[i] != m[M.s - 1 - i]) M.is_pal = false;
        if (m[i] == '1') {
            M.act.push_back(i);
            M.k++;
        }
    }
    return M;
}

// Mode:
//   0 = Physical double-stranded 5'->3' M-coverage on (w, rc(w)) [equals (M, rc)-completeness when M = M^rev]
//   1 = Top-strand (M, rc)-quotient coverage: every {x, rc(x)} hit by pi_M(w)
//   2 = Single-stranded M-coverage on w alone
struct Precomp64 {
    int q = 2, s = 0, k = 0;
    int num_s = 0, num_k = 0, num_items = 0, max_gain = 1, shift_mul = 1;
    std::vector<uint64_t> bmask;
    std::vector<int> zero_starts;
    std::vector<int> item_a, item_b, pow_q;
};

static Precomp64 build_precomp(const MaskSpec& M, int mode) {
    Precomp64 P;
    P.q = M.q;
    P.s = M.s;
    P.k = M.k;
    P.num_s = ipow(M.q, M.s);
    P.num_k = ipow(M.q, M.k);
    P.shift_mul = ipow(M.q, M.s - 1);
    P.pow_q.resize(M.s);
    P.pow_q[M.s - 1] = 1;
    for (int j = M.s - 2; j >= 0; --j) P.pow_q[j] = P.pow_q[j + 1] * M.q;

    auto decode = [&](int c, int L) {
        std::vector<int> v(L);
        for (int i = L - 1; i >= 0; --i) { v[i] = c % M.q; c /= M.q; }
        return v;
    };
    auto encode = [&](const std::vector<int>& v) {
        int c = 0;
        for (int x : v) c = c * M.q + x;
        return c;
    };
    auto rc_vec = [&](const std::vector<int>& v) {
        int L = static_cast<int>(v.size());
        std::vector<int> r(L);
        for (int i = 0; i < L; ++i) r[i] = (M.q - 1) - v[L - 1 - i];
        return r;
    };
    auto pi = [&](const std::vector<int>& u) {
        std::vector<int> x(M.k);
        for (int r = 0; r < M.k; ++r) x[r] = u[M.act[r]];
        return x;
    };

    P.item_a.resize(P.num_s);
    P.item_b.assign(P.num_s, -1);

    if (mode == 2) {
        P.num_items = P.num_k;
        P.max_gain = 1;
        for (int u = 0; u < P.num_s; ++u) {
            int x = encode(pi(decode(u, M.s)));
            P.item_a[u] = x;
            if (x == 0) P.zero_starts.push_back(u);
        }
    } else if (mode == 1 || (mode == 0 && M.is_pal)) {
        std::vector<int> orb(P.num_k, -1);
        for (int x = 0; x < P.num_k; ++x) {
            if (orb[x] != -1) continue;
            int rx = encode(rc_vec(decode(x, M.k)));
            orb[x] = orb[rx] = P.num_items++;
        }
        P.max_gain = 1;
        for (int u = 0; u < P.num_s; ++u) {
            int x = encode(pi(decode(u, M.s)));
            P.item_a[u] = orb[x];
            if (x == 0) P.zero_starts.push_back(u);
        }
    } else {
        P.num_items = P.num_k;
        P.max_gain = 2;
        for (int u = 0; u < P.num_s; ++u) {
            auto uv = decode(u, M.s);
            int xa = encode(pi(uv));
            int xb = encode(pi(rc_vec(uv)));
            P.item_a[u] = xa;
            P.item_b[u] = (xb == xa) ? -1 : xb;
            if (xa == 0) P.zero_starts.push_back(u);
        }
    }

    if (P.num_items <= 64) {
        P.bmask.resize(P.num_s, 0);
        for (int u = 0; u < P.num_s; ++u) {
            uint64_t bm = 1ULL << P.item_a[u];
            if (P.item_b[u] != -1) bm |= (1ULL << P.item_b[u]);
            P.bmask[u] = bm;
        }
    }
    return P;
}

static std::string encode_word_str(const std::vector<int>& w, int q) {
    const char* alph = (q == 4) ? "ACGT" : "01234567";
    std::string out;
    out.reserve(w.size());
    for (int x : w) out.push_back(alph[x]);
    return out;
}

// Exact exhaustive branch-ordered 64-bit circular solver
static bool exact_circular_64(const Precomp64& P, int n, std::string& out_word, uint64_t node_lim = 150000000ULL, bool* timed_out = nullptr) {
    assert(P.num_items <= 64);
    uint64_t full = (P.num_items == 64) ? ~0ULL : ((1ULL << P.num_items) - 1ULL);

    if (n < P.s) {
        int total = ipow(P.q, n);
        std::vector<int> w(n);
        for (int code = 0; code < total; ++code) {
            int tmp = code;
            for (int i = n - 1; i >= 0; --i) { w[i] = tmp % P.q; tmp /= P.q; }
            if (w[0] != 0) continue;
            uint64_t c = 0;
            for (int i = 0; i < n; ++i) {
                int u = 0;
                for (int j = 0; j < P.s; ++j) u = u * P.q + w[(i + j) % n];
                c |= P.bmask[u];
            }
            if (c == full) {
                out_word = encode_word_str(w, P.q);
                return true;
            }
        }
        return false;
    }

    std::vector<int> w(n, 0);
    uint64_t nodes = 0;
    bool found = false, to = false;

    auto dfs = [&](auto& self, int pos, int cur_u, uint64_t cov) -> void {
        if (found || to) return;
        if (++nodes > node_lim) { to = true; return; }
        int unc = P.num_items - __builtin_popcountll(cov);
        int rem = n - (pos - P.s + 1);
        if (unc > P.max_gain * rem) return;

        if (pos == n) {
            int u = cur_u;
            uint64_t c = cov;
            for (int r = 0; r < P.s - 1; ++r) {
                u = (u % P.shift_mul) * P.q + w[r];
                c |= P.bmask[u];
                if (P.num_items - __builtin_popcountll(c) > P.max_gain * (P.s - 2 - r)) return;
            }
            if (c == full) found = true;
            return;
        }

        int base = (cur_u % P.shift_mul) * P.q;
        int ord[8], gn[8];
        for (int c = 0; c < P.q; ++c) {
            ord[c] = c;
            gn[c] = __builtin_popcountll(cov | P.bmask[base + c]);
        }
        for (int i = 1; i < P.q; ++i) {
            int oc = ord[i], gc = gn[i], j = i - 1;
            while (j >= 0 && gn[j] < gc) { ord[j + 1] = ord[j]; gn[j + 1] = gn[j]; --j; }
            ord[j + 1] = oc; gn[j + 1] = gc;
        }
        for (int i = 0; i < P.q; ++i) {
            int c = ord[i];
            w[pos] = c;
            self(self, pos + 1, base + c, cov | P.bmask[base + c]);
            if (found || to) return;
        }
    };

    for (int u0 : P.zero_starts) {
        int tmp = u0;
        for (int i = P.s - 1; i >= 0; --i) { w[i] = tmp % P.q; tmp /= P.q; }
        if (P.q == 4) {
            int fm = -1;
            for (int i = 0; i < P.s; ++i) if (w[i] == 1 || w[i] == 2) { fm = w[i]; break; }
            if (fm == 2) continue;
        }
        dfs(dfs, P.s, u0, P.bmask[u0]);
        if (found) {
            out_word = encode_word_str(w, P.q);
            return true;
        }
        if (to) {
            if (timed_out) *timed_out = true;
            return false;
        }
    }
    return false;
}

// Exact exhaustive branch-ordered 64-bit linear solver
static bool exact_linear_64(const Precomp64& P, int n, std::string& out_word, uint64_t node_lim = 80000000ULL, bool* timed_out = nullptr) {
    assert(P.num_items <= 64);
    if (n < P.s) return false;
    uint64_t full = (P.num_items == 64) ? ~0ULL : ((1ULL << P.num_items) - 1ULL);

    std::vector<int> w(n, 0);
    uint64_t nodes = 0;
    bool found = false, to = false;

    auto dfs = [&](auto& self, int pos, int cur_u, uint64_t cov) -> void {
        if (found || to) return;
        if (++nodes > node_lim) { to = true; return; }
        int unc = P.num_items - __builtin_popcountll(cov);
        int rem = n - pos;
        if (unc > P.max_gain * rem) return;

        if (pos == n) {
            if (cov == full) found = true;
            return;
        }

        int base = (cur_u % P.shift_mul) * P.q;
        int ord[8], gn[8];
        for (int c = 0; c < P.q; ++c) {
            ord[c] = c;
            gn[c] = __builtin_popcountll(cov | P.bmask[base + c]);
        }
        for (int i = 1; i < P.q; ++i) {
            int oc = ord[i], gc = gn[i], j = i - 1;
            while (j >= 0 && gn[j] < gc) { ord[j + 1] = ord[j]; gn[j + 1] = gn[j]; --j; }
            ord[j + 1] = oc; gn[j + 1] = gc;
        }
        for (int i = 0; i < P.q; ++i) {
            int c = ord[i];
            w[pos] = c;
            self(self, pos + 1, base + c, cov | P.bmask[base + c]);
            if (found || to) return;
        }
    };

    // WLOG w[0] in {0, 1} for q=4? Actually for ANY even q, by complement swap {a, bar(a)} <-> {0, q-1} and bar swap 0 <-> q-1, w[0] = 0 WLOG!
    for (int u0 = 0; u0 < P.num_s / P.q; ++u0) {
        int tmp = u0;
        for (int i = P.s - 1; i >= 0; --i) { w[i] = tmp % P.q; tmp /= P.q; }
        if (P.q == 4) {
            int fm = -1;
            for (int i = 1; i < P.s; ++i) if (w[i] == 1 || w[i] == 2) { fm = w[i]; break; }
            if (fm == 2) continue;
        }
        dfs(dfs, P.s, u0, P.bmask[u0]);
        if (found) {
            out_word = encode_word_str(w, P.q);
            return true;
        }
        if (to) {
            if (timed_out) *timed_out = true;
            return false;
        }
    }
    return false;
}

// Lookahead + Cold Simulated Annealing solver for larger weights/spans (e.g. k=6)
static bool cold_sa_circular(const Precomp64& P, int n, std::string& out_word, int restarts, int sa_steps, uint64_t seed) {
    if (n < P.s) return false;
    std::mt19937_64 rng(seed);
    std::vector<int> w(n), win_u(n), cnt(P.num_items, 0);
    int look_depth = (P.q == 4) ? 3 : 5;

    for (int rst = 0; rst < restarts; ++rst) {
        std::fill(cnt.begin(), cnt.end(), 0);
        int covered = 0;
        auto add_u = [&](int u) {
            int a = P.item_a[u]; if (cnt[a]++ == 0) covered++;
            int b = P.item_b[u]; if (b != -1 && cnt[b]++ == 0) covered++;
        };
        auto rem_u = [&](int u) {
            int b = P.item_b[u]; if (b != -1 && --cnt[b] == 0) covered--;
            int a = P.item_a[u]; if (--cnt[a] == 0) covered--;
        };

        int u0 = static_cast<int>(rng() % P.num_s), tmp = u0;
        for (int i = P.s - 1; i >= 0; --i) { w[i] = tmp % P.q; tmp /= P.q; }
        add_u(u0);
        int cur_u = u0;

        for (int pos = P.s; pos < n; ++pos) {
            int best_gain = -1, best_first_c = 0, ties = 0;
            int rem_len = std::min(look_depth, n - pos);
            int leaves = ipow(P.q, rem_len);
            for (int lf = 0; lf < leaves; ++lf) {
                int code = lf, digits[8];
                for (int d = rem_len - 1; d >= 0; --d) { digits[d] = code % P.q; code /= P.q; }
                int u = cur_u, gain = 0, touched[16], nt = 0;
                for (int d = 0; d < rem_len; ++d) {
                    u = (u % P.shift_mul) * P.q + digits[d];
                    int a = P.item_a[u]; if (cnt[a] == 0) { cnt[a] = 1; touched[nt++] = a; gain++; }
                    int b = P.item_b[u]; if (b != -1 && cnt[b] == 0) { cnt[b] = 1; touched[nt++] = b; gain++; }
                }
                for (int t = 0; t < nt; ++t) cnt[touched[t]] = 0;
                if (gain > best_gain) { best_gain = gain; best_first_c = digits[0]; ties = 1; }
                else if (gain == best_gain && (rng() % (++ties)) == 0) best_first_c = digits[0];
            }
            w[pos] = best_first_c;
            cur_u = (cur_u % P.shift_mul) * P.q + best_first_c;
            add_u(cur_u);
        }

        std::fill(cnt.begin(), cnt.end(), 0);
        covered = 0;
        for (int i = 0; i < n; ++i) {
            int u = 0;
            for (int j = 0; j < P.s; ++j) u = u * P.q + w[(i + j) % n];
            win_u[i] = u;
            add_u(u);
        }
        if (covered == P.num_items) {
            out_word = encode_word_str(w, P.q);
            return true;
        }

        for (int st = 0; st < sa_steps; ++st) {
            double temp = 0.04 + 0.18 * (1.0 - static_cast<double>(st) / sa_steps);
            int pos = static_cast<int>(rng() % n);
            int u_at_pos = win_u[pos];
            bool red = (cnt[P.item_a[u_at_pos]] >= 2) && (P.item_b[u_at_pos] == -1 || cnt[P.item_b[u_at_pos]] >= 2);
            if (!red && (st & 3) != 0) {
                for (int tr = 0; tr < 5; ++tr) {
                    int p2 = static_cast<int>(rng() % n), u2 = win_u[p2];
                    if (cnt[P.item_a[u2]] >= 2 && (P.item_b[u2] == -1 || cnt[P.item_b[u2]] >= 2)) {
                        pos = (p2 + static_cast<int>(rng() % P.s)) % n;
                        break;
                    }
                }
            }

            int old_c = w[pos];
            int new_c = (old_c + 1 + static_cast<int>(rng() % (P.q - 1))) % P.q;
            int diff_c = new_c - old_c;
            int old_cov = covered;
            for (int j = 0; j < P.s; ++j) {
                int idx = (pos - j + n) % n;
                rem_u(win_u[idx]);
                add_u(win_u[idx] + diff_c * P.pow_q[j]);
            }
            if (covered >= old_cov || std::generate_canonical<double, 32>(rng) < std::exp((covered - old_cov) / temp)) {
                w[pos] = new_c;
                for (int j = 0; j < P.s; ++j) {
                    int idx = (pos - j + n) % n;
                    win_u[idx] += diff_c * P.pow_q[j];
                }
                if (covered == P.num_items) {
                    out_word = encode_word_str(w, P.q);
                    return true;
                }
            } else {
                for (int j = 0; j < P.s; ++j) {
                    int idx = (pos - j + n) % n;
                    rem_u(win_u[idx] + diff_c * P.pow_q[j]);
                    add_u(win_u[idx]);
                }
            }
        }
    }
    return false;
}

// Combinatorial check of our Self-Mirrored Submask Translation Obstruction Theorem!
static bool has_self_mirrored_submask_translation(const MaskSpec& M) {
    assert(M.is_pal);
    int k = M.k, s = M.s;
    std::vector<bool> in_I(s, false);
    for (int idx : M.act) in_I[idx] = true;

    // Enumerate non-empty subsets A of M.act (2^k <= 64 for k <= 6!)
    for (int mask = 1; mask < (1 << k); ++mask) {
        std::vector<int> A;
        for (int r = 0; r < k; ++r) if ((mask >> r) & 1) A.push_back(M.act[r]);
        if (A.size() < 3) continue;
        // Check condition 2: A has at least one complete rho-pair AND at least one unpaired singleton
        bool has_pair = false, has_single = false;
        for (int x : A) {
            int rx = s - 1 - x;
            bool rx_in_A = std::binary_search(A.begin(), A.end(), rx);
            if (rx_in_A && rx != x) has_pair = true;
            if (!rx_in_A) has_single = true;
        }
        if (!has_pair || !has_single) continue;
        // Check condition 1: rho(A) == A + tau for some tau != 0!
        std::vector<int> rhoA;
        rhoA.reserve(A.size());
        for (int i = static_cast<int>(A.size()) - 1; i >= 0; --i) rhoA.push_back(s - 1 - A[i]);
        int tau = rhoA[0] - A[0];
        if (tau == 0) continue;
        bool match = true;
        for (size_t j = 1; j < A.size(); ++j) {
            if (rhoA[j] - A[j] != tau) { match = false; break; }
        }
        if (match) return true;
    }
    return false;
}

int main() {
    std::cout << "=== 1. BINARY (q=2) PALINDROMIC MASKS: EXACT CIRCULAR, LINEAR, AND SINGLE-STRANDED ===\n";
    std::vector<std::string> pal2 = {
        "11", "101", "1001", "10001", "100001", "1000001",
        "111", "10101", "1001001", "100010001",
        "1111", "11011", "110011", "1100011", "11000011", "101101", "1010101", "10011001", "10100101",
        "11111", "1101011", "110010011", "101010101"
    };
    for (const auto& m : pal2) {
        auto M = parse_mask(m, 2);
        auto P_ds = build_precomp(M, 0);
        auto P_ss = build_precomp(M, 2);
        int floor_c = P_ds.num_items;
        int opt_c = -1, opt_l = -1, opt_ss = -1;
        std::string wc, wl, wss;
        for (int n = floor_c; n <= floor_c + 8; ++n) if (exact_circular_64(P_ds, n, wc)) { opt_c = n; break; }
        if (M.s <= 9) {
            for (int n = floor_c + M.s - 1; n <= floor_c + M.s + 6; ++n) if (exact_linear_64(P_ds, n, wl)) { opt_l = n; break; }
        }
        if (M.k <= 4 || m == "11111") {
            for (int n = P_ss.num_items; n <= P_ss.num_items + 6; ++n) if (exact_circular_64(P_ss, n, wss)) { opt_ss = n; break; }
        }
        std::cout << "q=2 M=" << m << " (s=" << M.s << ", k=" << M.k << ") floor=" << floor_c
                  << " | L_rc=" << opt_c << " (" << wc << ")"
                  << " | L_rc_lin=" << opt_l
                  << " | L_ss=" << opt_ss << "\n";
    }

    std::cout << "\n=== 2. 4-LETTER DNA (q=4) EXACT CIRCULAR & LINEAR OPTIMA (k=2, 3) ===\n";
    for (const std::string& m : {"11", "101", "1001", "10001", "100001"}) {
        auto M = parse_mask(m, 4);
        auto P = build_precomp(M, 0);
        int opt_c = -1, opt_l = -1;
        std::string wc, wl;
        for (int n = 10; n <= 14; ++n) if (exact_circular_64(P, n, wc)) { opt_c = n; break; }
        for (int n = 10 + M.s - 1; n <= 10 + M.s + 4; ++n) if (exact_linear_64(P, n, wl)) { opt_l = n; break; }
        std::cout << "q=4 k=2 M=" << m << " (s=" << M.s << ") floor=10 | L_4^rc=" << opt_c << " (" << wc << ") | L_4^rc_lin=" << opt_l << " (" << wl << ")\n";
    }
    for (const std::string& m : {"111", "10101", "1001001", "1101", "11001", "110001"}) {
        auto M = parse_mask(m, 4);
        auto P = build_precomp(M, 0);
        int opt_c = -1;
        std::string wc;
        for (int n = 32; n <= 36; ++n) if (exact_circular_64(P, n, wc)) { opt_c = n; break; }
        std::cout << "q=4 k=3 M=" << m << " (pal=" << M.is_pal << ") floor=32 | L_4^ds=" << opt_c << " (" << wc << ")\n";
    }

    std::cout << "\n=== 3. BINARY (q=2) PALINDROMIC k=6: BEATING CONTIGUOUS L_2(6)=42 (floor M_2(6)=36) ===\n";
    for (const std::string& m : {"11100111", "1101001011", "1011001101", "1001111001", "100011110001"}) {
        auto M = parse_mask(m, 2);
        auto P = build_precomp(M, 0);
        int opt_c = -1;
        std::string wc;
        for (int n = 36; n <= 41; ++n) {
            bool to = false;
            if (exact_circular_64(P, n, wc, 160000000ULL, &to)) { opt_c = n; break; }
            assert(!to);
        }
        std::cout << "EXACT q=2 PAL k=6 M=" << m << " (s=" << M.s << ") -> L_2^rc = " << opt_c
                  << " < 42 = L_2(6) | submask_obs=" << has_self_mirrored_submask_translation(M)
                  << " | word=" << wc << "\n";
    }

    std::cout << "\n=== 4. ASYMMETRIC MASKS (M != M^rev): PHYSICAL dsDNA vs QUOTIENT & BARRIER COLLAPSE ===\n";
    for (const std::string& m : {"1101", "11001", "110001", "11101", "1000111", "10010101", "100100101", "1111101", "11101011"}) {
        auto M = parse_mask(m, 2);
        auto P_ds = build_precomp(M, 0);
        auto P_qt = build_precomp(M, 1);
        int opt_ds = -1, opt_qt = -1;
        std::string wds, wqt;
        int start_ds = 1 << (M.k - 1);
        for (int n = start_ds; n <= P_qt.num_items + 6; ++n) {
            bool to = false;
            if (exact_circular_64(P_ds, n, wds, 250000000ULL, &to)) { opt_ds = n; break; }
            assert(!to);
        }
        for (int n = P_qt.num_items; n <= P_qt.num_items + 6; ++n) {
            bool to = false;
            if (exact_circular_64(P_qt, n, wqt, 250000000ULL, &to)) { opt_qt = n; break; }
            assert(!to);
        }
        std::cout << "EXACT q=2 ASYM k=" << M.k << " M=" << m << " | physical L_2^ds=" << opt_ds << " (" << wds
                  << ") | quotient L_2^quot=" << opt_qt << " (" << wqt << ")\n";
    }
    for (const std::string& m : {"100110111", "100111011", "101110011", "110011011"}) {
        auto M = parse_mask(m, 2);
        auto P_ds = build_precomp(M, 0);
        std::string wds;
        int best = -1;
        for (int n = 32; n <= 37; ++n) {
            if (cold_sa_circular(P_ds, n, wds, 75, 100000, 1700 + n)) { best = n; break; }
        }
        std::cout << "q=2 ASYM k=6 M=" << m << " (s=" << M.s << ", center=" << m[M.s / 2]
                  << ") -> L_2^ds = " << best
                  << (best == 32 ? " [EXACT 2^6/2=32 < M_2(6)=36 < L_2(6)=42!!]"
                                 : (best == 36 ? " [HITS M_2(6)=36 < L_2(6)=42]" : " [< L_2(6)=42]"))
                  << " | word=" << wds << "\n";
    }

    return 0;
}
