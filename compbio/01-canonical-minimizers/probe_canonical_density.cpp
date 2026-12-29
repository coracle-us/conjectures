#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using i128 = __int128_t;
using u64 = uint64_t;

struct Frac {
    i128 num;
    i128 den;

    static i128 gcd128(i128 a, i128 b) {
        if (a < 0) a = -a;
        if (b < 0) b = -b;
        while (b != 0) {
            i128 t = a % b;
            a = b;
            b = t;
        }
        return a;
    }

    Frac(i128 n = 0, i128 d = 1) {
        if (d < 0) { n = -n; d = -d; }
        i128 g = gcd128(n, d);
        if (g > 0) { n /= g; d /= g; }
        num = n;
        den = d;
    }

    bool operator<(const Frac& o) const { return num * o.den < o.num * den; }
    bool operator<=(const Frac& o) const { return num * o.den <= o.num * den; }
    bool operator>(const Frac& o) const { return num * o.den > o.num * den; }
    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Frac& o) const { return !(*this == o); }

    Frac operator-(const Frac& o) const {
        return Frac(num * o.den - o.num * den, den * o.den);
    }
};

std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = false;
    if (x < 0) { neg = true; x = -x; }
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + (x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

std::string frac_to_str(const Frac& f) {
    if (f.den == 1) return i128_to_str(f.num);
    return i128_to_str(f.num) + "/" + i128_to_str(f.den);
}

double frac_to_double(const Frac& f) {
    return static_cast<double>(f.num) / static_cast<double>(f.den);
}

u64 ipow(u64 base, int exp) {
    u64 r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

i128 ipow128(i128 base, int exp) {
    i128 r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

// Reverse complement of base-q integer encoding of length L, where comp(a) = (q - 1) - a.
u64 rc_word(u64 x, int q, int L) {
    u64 res = 0;
    for (int i = 0; i < L; ++i) {
        u64 digit = x % q;
        x /= q;
        res = res * q + ((q - 1) - digit);
    }
    return res;
}

std::string decode_word(u64 x, int q, int L) {
    static const char* dna = "ACGT";
    std::string s(L, '0');
    for (int i = L - 1; i >= 0; --i) {
        u64 d = x % q;
        x /= q;
        s[i] = (q == 4) ? dna[d] : char('0' + d);
    }
    return s;
}

// Mobius function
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

// Aperiodic necklaces M_q(p)
i128 aperiodic_necklaces(int q, int p) {
    i128 sum = 0;
    for (int d = 1; d <= p; ++d) {
        if (p % d == 0) {
            sum += mobius(p / d) * ipow128(q, d);
        }
    }
    return sum / p;
}

// Kille et al. (2024) forward lower bound g_q(w, k)
Frac kille_g(int q, int w, int k) {
    int L = w + k;
    i128 num = 0;
    for (int p = 1; p <= L; ++p) {
        if (L % p == 0) {
            i128 M = aperiodic_necklaces(q, p);
            i128 ceil_pw = (p + w - 1) / w;
            num += M * ceil_pw;
        }
    }
    return Frac(num, ipow128(q, L));
}

// Strengthened Kille et al. bound g'_q(w, k) = max_{0 <= m <= 2w} g_q(w, k + m)
Frac kille_g_prime(int q, int w, int k) {
    Frac best = kille_g(q, w, k);
    for (int m = 1; m <= 2 * w; ++m) {
        Frac cand = kille_g(q, w, k + m);
        if (best < cand) best = cand;
    }
    return best;
}

// Evaluate ANY set-valued local scheme F[W] (bitmask over 0..w-1) via exact (2w+k-2)-mer contexts.
Frac eval_scheme_exact(int q, int w, int k, const std::vector<uint32_t>& F) {
    int ell = w + k - 1;
    int C = 2 * w + k - 2;
    u64 Q_ell = ipow(q, ell);
    u64 Q_C = ipow(q, C);
    assert(F.size() == Q_ell);

    std::vector<u64> pow_q(w + 1, 1);
    for (int i = 1; i <= w; ++i) pow_q[i] = pow_q[i - 1] * q;

    u64 sampled = 0;
    for (u64 U = 0; U < Q_C; ++U) {
        bool hit = false;
        for (int i = 0; i < w; ++i) {
            int rel = w - 1 - i;
            u64 W = (U / pow_q[rel]) % Q_ell;
            if ((F[W] >> rel) & 1U) {
                hit = true;
                break;
            }
        }
        if (hit) ++sampled;
    }
    return Frac(sampled, Q_C);
}

// Check if single-position scheme f[W] is forward: f(W1) >= f(W0) - 1 on all B in Sigma^(w+k).
bool is_forward_scheme(int q, int w, int k, const std::vector<int>& f) {
    int ell = w + k - 1;
    u64 Q_ell = ipow(q, ell);
    u64 Q_B = Q_ell * q;
    for (u64 B = 0; B < Q_B; ++B) {
        u64 W0 = B / q;
        u64 W1 = B % Q_ell;
        if (f[W1] < f[W0] - 1) return false;
    }
    return true;
}

// Evaluate single-position forward scheme via (w+k)-mer charged edges and cross-check.
Frac eval_forward_edges(int q, int w, int k, const std::vector<int>& f) {
    int ell = w + k - 1;
    u64 Q_ell = ipow(q, ell);
    u64 Q_B = Q_ell * q;
    u64 charged = 0;
    for (u64 B = 0; B < Q_B; ++B) {
        u64 W0 = B / q;
        u64 W1 = B % Q_ell;
        if (f[W1] != f[W0] - 1) ++charged;
    }
    return Frac(charged, Q_B);
}

enum class TieMode {
    FWD_OR_T1, // leftmost on read strand
    T2_CANON,  // leftmost if W <= rc(W), else rightmost
    T2A_CANON, // T2, except if W == rc(W) select {min_idx, max_idx} (strict Mode A)
    T3_INNER   // Martayan-Groot Koerkamp innermost, fallback W <= rc(W)
};

// Build set-valued scheme F[W] from orbit_of_kmer[x] and rank_of_orbit[orb].
std::vector<uint32_t> build_minimizer_scheme(
    int q, int w, int k,
    const std::vector<int>& orbit_of_kmer,
    const std::vector<int>& rank_of_orbit,
    TieMode mode,
    std::vector<int>* single_pos_out = nullptr
) {
    int ell = w + k - 1;
    u64 Q_k = ipow(q, k);
    u64 Q_ell = ipow(q, ell);
    std::vector<u64> pow_q(w + 1, 1);
    for (int i = 1; i <= w; ++i) pow_q[i] = pow_q[i - 1] * q;

    std::vector<uint32_t> F(Q_ell, 0);
    if (single_pos_out) single_pos_out->assign(Q_ell, 0);

    for (u64 W = 0; W < Q_ell; ++W) {
        int best_r = 1e9;
        for (int j = 0; j < w; ++j) {
            u64 km = (W / pow_q[w - 1 - j]) % Q_k;
            int r = rank_of_orbit[orbit_of_kmer[km]];
            if (r < best_r) best_r = r;
        }
        std::vector<int> ties;
        for (int j = 0; j < w; ++j) {
            u64 km = (W / pow_q[w - 1 - j]) % Q_k;
            if (rank_of_orbit[orbit_of_kmer[km]] == best_r) ties.push_back(j);
        }
        u64 rcW = rc_word(W, q, ell);
        int chosen = ties.front();
        if (mode == TieMode::FWD_OR_T1) {
            chosen = ties.front();
            F[W] = (1U << chosen);
        } else if (mode == TieMode::T2_CANON) {
            chosen = (W <= rcW) ? ties.front() : ties.back();
            F[W] = (1U << chosen);
        } else if (mode == TieMode::T2A_CANON) {
            if (W < rcW) {
                chosen = ties.front();
                F[W] = (1U << chosen);
            } else if (W > rcW) {
                chosen = ties.back();
                F[W] = (1U << chosen);
            } else {
                // W == rcW: ties is automatically symmetric (j in ties <=> w-1-j in ties).
                // Pick innermost symmetric pair (or singleton midpoint if present!).
                int best_dist = 1e9;
                int best_j = ties.front();
                for (int j : ties) {
                    int dist = std::abs(2 * j - (w - 1));
                    if (dist < best_dist) {
                        best_dist = dist;
                        best_j = j;
                    }
                }
                F[W] = (1U << best_j) | (1U << (w - 1 - best_j));
                chosen = best_j;
            }
        } else if (mode == TieMode::T3_INNER) {
            int best_dist = 1e9;
            for (int j : ties) {
                int dist = std::abs(2 * j - (w - 1));
                if (dist < best_dist) best_dist = dist;
            }
            std::vector<int> inner_ties;
            for (int j : ties) {
                if (std::abs(2 * j - (w - 1)) == best_dist) inner_ties.push_back(j);
            }
            chosen = (W <= rcW) ? inner_ties.front() : inner_ties.back();
            F[W] = (1U << chosen);
        }
        if (single_pos_out) (*single_pos_out)[W] = chosen;
    }
    return F;
}

// Exact O(n^2 * 2^n) Subset DP + SOS Zeta Transform for ANY forward minimizer family
// (works for standard forward minimizers with n = q^k <= 16, T1 canonical, and T3 canonical!).
struct SubsetDPResult {
    Frac density;
    std::vector<int> best_order; // orbit indices from rank 0 to rank n-1
};

SubsetDPResult solve_forward_minimizer_subset_dp(
    int q, int w, int k,
    int num_orbits,
    const std::vector<int>& orbit_of_kmer,
    TieMode mode
) {
    assert(mode == TieMode::FWD_OR_T1 || mode == TieMode::T3_INNER);
    assert(num_orbits <= 20);

    int ell = w + k - 1;
    u64 Q_k = ipow(q, k);
    u64 Q_ell = ipow(q, ell);
    u64 Q_B = Q_ell * q;

    std::vector<u64> pow_q(w + 2, 1);
    for (int i = 1; i <= w + 1; ++i) pow_q[i] = pow_q[i - 1] * q;

    int rem_bits = num_orbits - 1;
    size_t rem_size = 1ULL << rem_bits;

    // For each orbit O, zeta[O][mask_without_O] stores number of B with (mask(B)\{O}) subseteq mask_without_O
    // that are UNCHARGED when O is the unique minimum orbit in B.
    std::vector<std::vector<uint32_t>> zeta(num_orbits, std::vector<uint32_t>(rem_size, 0));

    auto compress_mask = [](uint32_t mask, int skip_bit) -> uint32_t {
        uint32_t low = mask & ((1U << skip_bit) - 1U);
        uint32_t high = (mask >> (skip_bit + 1));
        return low | (high << skip_bit);
    };

    std::vector<int> b_orbs(w + 1);
    for (u64 B = 0; B < Q_B; ++B) {
        uint32_t full_mask = 0;
        uint32_t mid_mask = 0;
        for (int j = 0; j <= w; ++j) {
            u64 km = (B / pow_q[w - j]) % Q_k;
            int orb = orbit_of_kmer[km];
            b_orbs[j] = orb;
            full_mask |= (1U << orb);
            if (j >= 1 && j <= w - 1) mid_mask |= (1U << orb);
        }
        u64 W0 = B / q;
        u64 W1 = B % Q_ell;
        u64 rcW0 = (mode == TieMode::T3_INNER) ? rc_word(W0, q, ell) : 0;
        u64 rcW1 = (mode == TieMode::T3_INNER) ? rc_word(W1, q, ell) : 0;

        // Only orbits in mid_mask can EVER make B uncharged!
        uint32_t cand = mid_mask;
        while (cand) {
            int orb = std::countr_zero(cand);
            cand &= (cand - 1);

            bool uncharged = false;
            if (mode == TieMode::FWD_OR_T1) {
                // Uncharged iff b_orbs[0] != orb (since orb is in mid_mask).
                uncharged = (b_orbs[0] != orb);
            } else {
                // T3_INNER: orb hits both W0 and W1; compute exact chosen indices f0 and f1!
                auto pick_t3 = [&](int offset, u64 W, u64 rcW) {
                    int best_dist = 1e9;
                    for (int j = 0; j < w; ++j) {
                        if (b_orbs[offset + j] == orb) {
                            int dist = std::abs(2 * j - (w - 1));
                            if (dist < best_dist) best_dist = dist;
                        }
                    }
                    int first_j = -1, last_j = -1;
                    for (int j = 0; j < w; ++j) {
                        if (b_orbs[offset + j] == orb && std::abs(2 * j - (w - 1)) == best_dist) {
                            if (first_j == -1) first_j = j;
                            last_j = j;
                        }
                    }
                    return (W <= rcW) ? first_j : last_j;
                };
                int f0 = pick_t3(0, W0, rcW0);
                int f1 = pick_t3(1, W1, rcW1);
                uncharged = (f1 == f0 - 1);
            }

            if (uncharged) {
                uint32_t cm = compress_mask(full_mask & ~(1U << orb), orb);
                zeta[orb][cm] += 1;
            }
        }
    }

    // SOS DP (zeta transform over subsets) for each orbit O
    for (int orb = 0; orb < num_orbits; ++orb) {
        auto& arr = zeta[orb];
        for (int bit = 0; bit < rem_bits; ++bit) {
            size_t step = 1ULL << bit;
            for (size_t mask = 0; mask < rem_size; ++mask) {
                if (mask & step) {
                    arr[mask] += arr[mask ^ step];
                }
            }
        }
    }

    size_t total_states = 1ULL << num_orbits;
    uint32_t all_mask = static_cast<uint32_t>(total_states - 1);
    std::vector<int64_t> dp(total_states, -1);
    std::vector<int8_t> parent_orb(total_states, -1);
    dp[0] = 0;

    for (size_t S = 0; S < total_states - 1; ++S) {
        int64_t cur = dp[S];
        if (cur < 0) continue;
        uint32_t rem = all_mask ^ static_cast<uint32_t>(S);
        uint32_t iter = rem;
        while (iter) {
            int orb = std::countr_zero(iter);
            iter &= (iter - 1);
            uint32_t allowed_other = compress_mask(rem & ~(1U << orb), orb);
            int64_t cand_val = cur + zeta[orb][allowed_other];
            size_t next_S = S | (1ULL << orb);
            if (cand_val > dp[next_S]) {
                dp[next_S] = cand_val;
                parent_orb[next_S] = static_cast<int8_t>(orb);
            }
        }
    }

    int64_t max_uncharged = dp[total_states - 1];
    int64_t min_charged = static_cast<int64_t>(Q_B) - max_uncharged;

    // Reconstruct optimal order (rank 0 .. num_orbits-1)
    std::vector<int> order(num_orbits);
    size_t cur_S = total_states - 1;
    for (int pos = num_orbits - 1; pos >= 0; --pos) {
        int orb = parent_orb[cur_S];
        order[pos] = orb;
        cur_S ^= (1ULL << orb);
    }

    return {Frac(min_charged, Q_B), order};
}

// Exact Branch-and-Bound solver over canonical orbit permutations for ANY TieMode (especially T2 & T2A!).
// Uses monotone context-bitset popcount pruning + dsUHS early termination when all windows are covered!
struct ExactPermResult {
    Frac density;
    std::vector<int> best_order;
    u64 nodes_visited;
};

ExactPermResult solve_canonical_minimizer_bnb(
    int q, int w, int k,
    int num_orbits,
    const std::vector<int>& orbit_of_kmer,
    TieMode mode,
    const std::vector<int>& seed_order
) {
    int ell = w + k - 1;
    int C = 2 * w + k - 2;
    u64 Q_k = ipow(q, k);
    u64 Q_ell = ipow(q, ell);
    u64 Q_C = ipow(q, C);

    std::vector<u64> pow_q(C + 1, 1);
    for (int i = 1; i <= C; ++i) pow_q[i] = pow_q[i - 1] * q;

    // Precompute for each window W and each orbit orb:
    // mask of orbits in W, and the bitmask F_choice[W][orb] over {0..w-1} if orb is first to hit W!
    std::vector<uint32_t> win_orb_mask(Q_ell, 0);
    std::vector<std::vector<uint32_t>> win_choice_if_orb(Q_ell, std::vector<uint32_t>(num_orbits, 0));
    std::vector<std::vector<u64>> orb_windows(num_orbits);

    for (u64 W = 0; W < Q_ell; ++W) {
        u64 rcW = rc_word(W, q, ell);
        uint32_t m = 0;
        for (int j = 0; j < w; ++j) {
            u64 km = (W / pow_q[w - 1 - j]) % Q_k;
            m |= (1U << orbit_of_kmer[km]);
        }
        win_orb_mask[W] = m;
        for (int orb = 0; orb < num_orbits; ++orb) {
            if (!((m >> orb) & 1U)) continue;
            orb_windows[orb].push_back(W);
            std::vector<int> ties;
            for (int j = 0; j < w; ++j) {
                u64 km = (W / pow_q[w - 1 - j]) % Q_k;
                if (orbit_of_kmer[km] == orb) ties.push_back(j);
            }
            if (mode == TieMode::FWD_OR_T1) {
                win_choice_if_orb[W][orb] = (1U << ties.front());
            } else if (mode == TieMode::T2_CANON) {
                int c = (W <= rcW) ? ties.front() : ties.back();
                win_choice_if_orb[W][orb] = (1U << c);
            } else if (mode == TieMode::T2A_CANON) {
                if (W < rcW) {
                    win_choice_if_orb[W][orb] = (1U << ties.front());
                } else if (W > rcW) {
                    win_choice_if_orb[W][orb] = (1U << ties.back());
                } else {
                    int best_dist = 1e9, best_j = ties.front();
                    for (int j : ties) {
                        int d = std::abs(2 * j - (w - 1));
                        if (d < best_dist) { best_dist = d; best_j = j; }
                    }
                    win_choice_if_orb[W][orb] = (1U << best_j) | (1U << (w - 1 - best_j));
                }
            } else if (mode == TieMode::T3_INNER) {
                int best_dist = 1e9;
                for (int j : ties) {
                    int d = std::abs(2 * j - (w - 1));
                    if (d < best_dist) best_dist = d;
                }
                std::vector<int> inner;
                for (int j : ties) {
                    if (std::abs(2 * j - (w - 1)) == best_dist) inner.push_back(j);
                }
                int c = (W <= rcW) ? inner.front() : inner.back();
                win_choice_if_orb[W][orb] = (1U << c);
            }
        }
    }

    // Seed upper bound using seed_order
    std::vector<int> best_order = seed_order;
    std::vector<int> rank_seed(num_orbits, 0);
    for (int i = 0; i < num_orbits; ++i) rank_seed[seed_order[i]] = i;
    auto F_seed = build_minimizer_scheme(q, w, k, orbit_of_kmer, rank_seed, mode);
    Frac seed_frac = eval_scheme_exact(q, w, k, F_seed);
    // Exact sampled count out of Q_C:
    u64 best_sampled = static_cast<u64>((seed_frac.num * static_cast<i128>(Q_C)) / seed_frac.den);

    // Bitset representation of sampled contexts [0 .. Q_C)
    size_t num_words = (Q_C + 63) / 64;
    std::vector<u64> ctx_bits(num_words, 0);

    // Helper: set/clear context bits for (W, pos_mask) and track newly set bits in an undo stack!
    // Wait: for Q_C <= 16,777,216, let's see how many contexts one (W, j) touches:
    // Q_C / Q_ell = q^(w-1) contexts! For q=4, w=6, q^5 = 1024 contexts per window!
    // Recording newly flipped context indices (or word+mask pairs) on an undo vector is O(q^(w-1)) and zero allocation!
    std::vector<std::pair<uint32_t, u64>> undo_stack;
    undo_stack.reserve(Q_C);

    auto apply_window_choice = [&](u64 W, uint32_t pos_mask, u64& cur_sampled) {
        for (int j = 0; j < w; ++j) {
            if (!((pos_mask >> j) & 1U)) continue;
            // Window W is at offset i = w - 1 - j, so U = L * q^(ell + j) + W * q^j + R
            // with L in [0, q^(w-1-j)), R in [0, q^j).
            u64 q_j = pow_q[j];
            u64 stride = pow_q[ell + j];
            u64 base_W = W * q_j;
            u64 L_lim = pow_q[w - 1 - j];
            for (u64 L = 0; L < L_lim; ++L) {
                u64 start = L * stride + base_W;
                if (q_j >= 64) {
                    size_t w_start = start >> 6;
                    size_t w_cnt = q_j >> 6;
                    for (size_t wi = 0; wi < w_cnt; ++wi) {
                        u64 prev = ctx_bits[w_start + wi];
                        if (~prev != 0ULL) {
                            u64 added = ~prev;
                            ctx_bits[w_start + wi] = ~0ULL;
                            cur_sampled += std::popcount(added);
                            undo_stack.emplace_back(static_cast<uint32_t>(w_start + wi), added);
                        }
                    }
                } else {
                    for (u64 R = 0; R < q_j; ++R) {
                        u64 U = start + R;
                        uint32_t wi = static_cast<uint32_t>(U >> 6);
                        u64 bit = 1ULL << (U & 63);
                        if (!(ctx_bits[wi] & bit)) {
                            ctx_bits[wi] |= bit;
                            ++cur_sampled;
                            undo_stack.emplace_back(wi, bit);
                        }
                    }
                }
            }
        }
    };

    std::vector<int> cur_order(num_orbits, -1);
    u64 nodes = 0;

    // Order candidate orbits in seed_order priority for maximal immediate pruning
    std::vector<int> try_orbs = seed_order;

    auto dfs = [&](auto& self, int depth, uint32_t placed_mask, u64 decided_wins, u64 cur_sampled) -> void {
        ++nodes;
        if (decided_wins == Q_ell) {
            if (cur_sampled < best_sampled) {
                best_sampled = cur_sampled;
                best_order = cur_order;
                int fill_idx = depth;
                for (int orb : try_orbs) {
                    if (!((placed_mask >> orb) & 1U)) {
                        best_order[fill_idx++] = orb;
                    }
                }
            }
            return;
        }
        if (depth == num_orbits) return;

        for (int orb : try_orbs) {
            if ((placed_mask >> orb) & 1U) continue;

            size_t undo_mark = undo_stack.size();
            u64 next_sampled = cur_sampled;
            u64 newly_decided = 0;

            for (u64 W : orb_windows[orb]) {
                if ((win_orb_mask[W] & placed_mask) == 0) {
                    ++newly_decided;
                    apply_window_choice(W, win_choice_if_orb[W][orb], next_sampled);
                    if (next_sampled >= best_sampled) break;
                }
            }

            if (next_sampled < best_sampled && newly_decided > 0) {
                cur_order[depth] = orb;
                self(self, depth + 1, placed_mask | (1U << orb), decided_wins + newly_decided, next_sampled);
            } else if (newly_decided == 0 && next_sampled < best_sampled) {
                // Orbit hits zero undecided windows -> skip placing it before active orbits unless all remaining are dead!
                // Wait: because every window has non-empty win_orb_mask (w >= 1), if decided_wins < Q_ell,
                // there EXISTS at least one remaining orbit with newly_decided > 0!
                // Moving a dead orbit (newly_decided == 0) AFTER an active orbit NEVER changes any window choice!
                // PROOF: If orb hits ZERO windows outside placed_mask, then for every undecided window W,
                // orb is NOT in W, so placing orb now vs later has ZERO effect on W or any subsequent window!
                // Therefore skipping dead orbits when decided_wins < Q_ell is a 100% EXACT symmetry reduction!
            }

            while (undo_stack.size() > undo_mark) {
                auto [wi, bits] = undo_stack.back();
                undo_stack.pop_back();
                ctx_bits[wi] &= ~bits;
            }
        }
    };

    dfs(dfs, 0, 0, 0, 0);
    return {Frac(best_sampled, Q_C), best_order, nodes};
}

// Exact solver for FORWARD LOCAL SCHEMES (both unrestricted and canonical Mode B) via constraint-propagated B&B on B(q, ell).
Frac solve_forward_local_exact(int q, int w, int k, bool canonical_mode_b, int64_t seed_min_charged = -1, std::vector<int>* best_f_out = nullptr) {
    int ell = w + k - 1;
    int L = w + k;
    u64 Q_ell = ipow(q, ell);
    u64 Q_B = Q_ell * q;

    // Partition edges B in Sigma^(w+k) into disjoint pure (w+k)-necklaces for Kille-tight upper bound!
    std::vector<int> edge_cyc(Q_B, -1);
    std::vector<std::vector<u64>> necklaces;
    std::vector<int> neck_max_uncharged;
    u64 q_L1 = ipow(q, L - 1);
    for (u64 B = 0; B < Q_B; ++B) {
        if (edge_cyc[B] != -1) continue;
        int cid = static_cast<int>(necklaces.size());
        std::vector<u64> cyc;
        u64 cur = B;
        while (edge_cyc[cur] == -1) {
            edge_cyc[cur] = cid;
            cyc.push_back(cur);
            cur = (cur % q_L1) * q + (cur / q_L1);
        }
        int p = static_cast<int>(cyc.size());
        int ceil_pw = (p + w - 1) / w;
        neck_max_uncharged.push_back(p - ceil_pw);
        necklaces.push_back(std::move(cyc));
    }

    // Group vertices into decision variables (singletons for forward, or {W, rc(W)} orbits for canonical Mode B)
    std::vector<int> var_of_win(Q_ell, -1);
    std::vector<int> sign_of_win(Q_ell, +1); // +1 means f[W] = val, -1 means f[W] = w - 1 - val
    struct VarInfo {
        u64 w1;
        u64 w2; // w2 == w1 if singleton or palindrome
    };
    std::vector<VarInfo> vars;
    for (u64 W = 0; W < Q_ell; ++W) {
        if (var_of_win[W] != -1) continue;
        if (!canonical_mode_b) {
            int id = static_cast<int>(vars.size());
            var_of_win[W] = id;
            sign_of_win[W] = +1;
            vars.push_back({W, W});
        } else {
            u64 rcW = rc_word(W, q, ell);
            int id = static_cast<int>(vars.size());
            if (rcW == W) {
                var_of_win[W] = id;
                sign_of_win[W] = +1;
                vars.push_back({W, W});
            } else {
                var_of_win[W] = id;
                sign_of_win[W] = +1;
                var_of_win[rcW] = id;
                sign_of_win[rcW] = -1;
                vars.push_back({W, rcW});
            }
        }
    }

    int nvars = static_cast<int>(vars.size());
    std::vector<int> lo(Q_ell, 0), hi(Q_ell, w - 1);

    auto propagate = [&](std::vector<int>& cur_lo, std::vector<int>& cur_hi) -> bool {
        bool changed = true;
        while (changed) {
            changed = false;
            // Sync canonical pairs if canonical_mode_b
            if (canonical_mode_b) {
                for (const auto& v : vars) {
                    if (v.w1 != v.w2) {
                        int nlo1 = std::max(cur_lo[v.w1], (w - 1) - cur_hi[v.w2]);
                        int nhi1 = std::min(cur_hi[v.w1], (w - 1) - cur_lo[v.w2]);
                        if (nlo1 > nhi1) return false;
                        if (nlo1 != cur_lo[v.w1] || nhi1 != cur_hi[v.w1]) {
                            cur_lo[v.w1] = nlo1; cur_hi[v.w1] = nhi1; changed = true;
                        }
                        int nlo2 = (w - 1) - cur_hi[v.w1];
                        int nhi2 = (w - 1) - cur_lo[v.w1];
                        if (nlo2 != cur_lo[v.w2] || nhi2 != cur_hi[v.w2]) {
                            cur_lo[v.w2] = nlo2; cur_hi[v.w2] = nhi2; changed = true;
                        }
                    }
                }
            }
            // Forward edge constraints: f(W1) >= f(W0) - 1  <=>  lo[W1] >= lo[W0] - 1 and hi[W0] <= hi[W1] + 1
            for (u64 B = 0; B < Q_B; ++B) {
                u64 W0 = B / q;
                u64 W1 = B % Q_ell;
                if (cur_lo[W1] < cur_lo[W0] - 1) {
                    cur_lo[W1] = cur_lo[W0] - 1;
                    if (cur_lo[W1] > cur_hi[W1]) return false;
                    changed = true;
                }
                if (cur_hi[W0] > cur_hi[W1] + 1) {
                    cur_hi[W0] = cur_hi[W1] + 1;
                    if (cur_lo[W0] > cur_hi[W0]) return false;
                    changed = true;
                }
            }
        }
        return true;
    };

    int64_t best_uncharged = -1;
    std::vector<int> best_f(Q_ell, 0);

    if (seed_min_charged >= 0 && seed_min_charged <= static_cast<int64_t>(Q_B)) {
        best_uncharged = static_cast<int64_t>(Q_B) - seed_min_charged;
    } else if (!canonical_mode_b) {
        best_uncharged = 0;
    }

    auto upper_bound_uncharged = [&](const std::vector<int>& cur_lo, const std::vector<int>& cur_hi) -> int64_t {
        int64_t ub = 0;
        for (size_t cid = 0; cid < necklaces.size(); ++cid) {
            int active_in_cyc = 0;
            for (u64 B : necklaces[cid]) {
                u64 W0 = B / q;
                u64 W1 = B % Q_ell;
                int a = std::max(cur_lo[W0], cur_lo[W1] + 1);
                int b = std::min(cur_hi[W0], cur_hi[W1] + 1);
                if (a <= b) ++active_in_cyc;
            }
            ub += std::min(active_in_cyc, neck_max_uncharged[cid]);
        }
        return ub;
    };

    auto dfs = [&](auto& self, std::vector<int> cur_lo, std::vector<int> cur_hi) -> void {
        if (!propagate(cur_lo, cur_hi)) return;
        int64_t ub = upper_bound_uncharged(cur_lo, cur_hi);
        if (ub <= best_uncharged) return;

        // Pick an unassigned variable with smallest domain > 1 (most constrained first!)
        int pick_var = -1;
        int best_dom = 1e9;
        for (int vid = 0; vid < nvars; ++vid) {
            u64 W = vars[vid].w1;
            int dom = cur_hi[W] - cur_lo[W] + 1;
            if (dom > 1 && dom < best_dom) {
                best_dom = dom;
                pick_var = vid;
            }
        }

        if (pick_var == -1) {
            // All variables fixed! ub is exact uncharged count!
            if (ub > best_uncharged) {
                best_uncharged = ub;
                best_f = cur_lo;
            }
            return;
        }

        u64 W = vars[pick_var].w1;
        // Try higher values first (larger f[W] allows f[W1] = f[W] - 1 uncharged outgoing transitions!)
        for (int val = cur_hi[W]; val >= cur_lo[W]; --val) {
            auto nlo = cur_lo;
            auto nhi = cur_hi;
            nlo[W] = nhi[W] = val;
            self(self, std::move(nlo), std::move(nhi));
        }
    };

    dfs(dfs, lo, hi);
    if (best_uncharged < 0) return Frac(1, 1); // infeasible
    if (best_f_out) *best_f_out = best_f;
    return Frac(static_cast<i128>(Q_B) - best_uncharged, Q_B);
}

// Exact solver for NON-FORWARD LOCAL SCHEMES (General, Canonical Mode B, Canonical Mode A)
// using fast context-bitset B&B for small Q_ell.
enum class LocalKind {
    GENERAL,
    CANON_MODE_B,
    CANON_MODE_A
};

Frac solve_local_scheme_bnb(int q, int w, int k, LocalKind kind, std::vector<uint32_t>* best_F_out = nullptr) {
    int ell = w + k - 1;
    int C = 2 * w + k - 2;
    u64 Q_ell = ipow(q, ell);
    u64 Q_C = ipow(q, C);
    assert(Q_C <= 2048); // up to 32 u64 words for super-fast exact B&B

    std::vector<u64> pow_q(C + 1, 1);
    for (int i = 1; i <= C; ++i) pow_q[i] = pow_q[i - 1] * q;

    struct OrbitVar {
        u64 w1;
        u64 w2; // w2 == w1 if singleton or palindrome
        std::vector<uint32_t> choices_w1;
        std::vector<uint32_t> choices_w2;
    };

    std::vector<bool> seen(Q_ell, false);
    std::vector<OrbitVar> vars;

    for (u64 W = 0; W < Q_ell; ++W) {
        if (seen[W]) continue;
        if (kind == LocalKind::GENERAL) {
            seen[W] = true;
            OrbitVar ov{W, W, {}, {}};
            for (int j = 0; j < w; ++j) {
                ov.choices_w1.push_back(1U << j);
                ov.choices_w2.push_back(1U << j);
            }
            vars.push_back(std::move(ov));
        } else {
            u64 rcW = rc_word(W, q, ell);
            if (rcW != W) {
                seen[W] = seen[rcW] = true;
                OrbitVar ov{W, rcW, {}, {}};
                for (int j = 0; j < w; ++j) {
                    ov.choices_w1.push_back(1U << j);
                    ov.choices_w2.push_back(1U << (w - 1 - j));
                }
                vars.push_back(std::move(ov));
            } else {
                seen[W] = true;
                OrbitVar ov{W, W, {}, {}};
                if (kind == LocalKind::CANON_MODE_B) {
                    for (int j = 0; j < w; ++j) {
                        ov.choices_w1.push_back(1U << j);
                        ov.choices_w2.push_back(1U << j);
                    }
                } else {
                    // CANON_MODE_A: ALL minimal non-empty strand-invariant subsets of {0..w-1}!
                    // Include singleton {(w-1)/2} if w is odd, AND all symmetric pairs {j, w-1-j}!
                    if (w % 2 == 1) {
                        uint32_t m = 1U << ((w - 1) / 2);
                        ov.choices_w1.push_back(m);
                        ov.choices_w2.push_back(m);
                    }
                    for (int j = 0; j < w / 2; ++j) {
                        uint32_t m = (1U << j) | (1U << (w - 1 - j));
                        ov.choices_w1.push_back(m);
                        ov.choices_w2.push_back(m);
                    }
                }
                vars.push_back(std::move(ov));
            }
        }
    }

    int nvars = static_cast<int>(vars.size());
    size_t nwords = (Q_C + 63) / 64;

    // Precompute bitset for each variable and each choice index
    std::vector<std::vector<std::vector<u64>>> var_choice_bits(nvars);
    for (int v = 0; v < nvars; ++v) {
        int nc = static_cast<int>(vars[v].choices_w1.size());
        var_choice_bits[v].assign(nc, std::vector<u64>(nwords, 0));
        for (int c = 0; c < nc; ++c) {
            auto add_win = [&](u64 W, uint32_t pmask) {
                for (u64 U = 0; U < Q_C; ++U) {
                    for (int i = 0; i < w; ++i) {
                        int rel = w - 1 - i;
                        if (((pmask >> rel) & 1U) && ((U / pow_q[rel]) % Q_ell) == W) {
                            var_choice_bits[v][c][U >> 6] |= (1ULL << (U & 63));
                        }
                    }
                }
            };
            add_win(vars[v].w1, vars[v].choices_w1[c]);
            if (vars[v].w2 != vars[v].w1) {
                add_win(vars[v].w2, vars[v].choices_w2[c]);
            }
        }
    }

    u64 best_sampled = Q_C + 1;
    // Seed best_sampled using forward local solver if applicable to get instant tight bound!
    if (kind != LocalKind::CANON_MODE_A && ell <= 5) {
        std::vector<int> fwd_f;
        Frac fwd_d = solve_forward_local_exact(q, w, k, kind == LocalKind::CANON_MODE_B, -1, &fwd_f);
        if (fwd_d.num < fwd_d.den) {
            best_sampled = static_cast<u64>((fwd_d.num * static_cast<i128>(Q_C)) / fwd_d.den);
            if (best_F_out) {
                best_F_out->assign(Q_ell, 0);
                for (u64 W = 0; W < Q_ell; ++W) (*best_F_out)[W] = (1U << fwd_f[W]);
            }
        }
    }

    std::vector<int> chosen_idx(nvars, 0);
    std::vector<int> best_chosen(nvars, 0);
    std::vector<u64> cur_bits(nwords, 0);

    auto dfs = [&](auto& self, int v, u64 cur_pop) -> void {
        if (v == nvars) {
            if (cur_pop < best_sampled) {
                best_sampled = cur_pop;
                best_chosen = chosen_idx;
            }
            return;
        }
        int nc = static_cast<int>(var_choice_bits[v].size());
        // Order choices by smallest incremental popcount!
        std::array<std::pair<u64, int>, 16> order_c;
        for (int c = 0; c < nc; ++c) {
            u64 npop = 0;
            for (size_t wi = 0; wi < nwords; ++wi) {
                npop += std::popcount(cur_bits[wi] | var_choice_bits[v][c][wi]);
            }
            order_c[c] = {npop, c};
        }
        std::sort(order_c.begin(), order_c.begin() + nc);

        std::vector<u64> saved = cur_bits;
        for (int idx = 0; idx < nc; ++idx) {
            auto [npop, c] = order_c[idx];
            if (npop >= best_sampled) break; // sorted! so remaining also >= best_sampled!
            for (size_t wi = 0; wi < nwords; ++wi) {
                cur_bits[wi] = saved[wi] | var_choice_bits[v][c][wi];
            }
            chosen_idx[v] = c;
            self(self, v + 1, npop);
        }
        cur_bits = std::move(saved);
    };

    bool had_seed = (best_sampled <= Q_C);
    u64 seed_val = best_sampled;
    dfs(dfs, 0, 0);

    if (best_F_out && (!had_seed || best_sampled < seed_val)) {
        best_F_out->assign(Q_ell, 0);
        for (int v = 0; v < nvars; ++v) {
            int c = best_chosen[v];
            (*best_F_out)[vars[v].w1] = vars[v].choices_w1[c];
            (*best_F_out)[vars[v].w2] = vars[v].choices_w2[c];
        }
    }
    return Frac(best_sampled, Q_C);
}

// Build canonical k-mer orbits for (q, k)
struct CanonicalOrbits {
    int num_orbits;
    std::vector<int> orbit_of_kmer;
    std::vector<std::pair<u64, u64>> orbit_reps; // (x, rc(x)) with x <= rc(x)
};

CanonicalOrbits build_canonical_orbits(int q, int k) {
    u64 Q_k = ipow(q, k);
    CanonicalOrbits co;
    co.orbit_of_kmer.assign(Q_k, -1);
    int id = 0;
    for (u64 x = 0; x < Q_k; ++x) {
        if (co.orbit_of_kmer[x] != -1) continue;
        u64 rcx = rc_word(x, q, k);
        co.orbit_of_kmer[x] = id;
        co.orbit_of_kmer[rcx] = id;
        co.orbit_reps.emplace_back(x, rcx);
        ++id;
    }
    co.num_orbits = id;
    return co;
}

int main() {
    auto t_start = std::chrono::steady_clock::now();

    std::cout << "=====================================================================================\n";
    std::cout << " EXACT ZERO-FLOAT CANONICAL MINIMIZER & LOCAL-SCHEME DENSITY SOLVER (q = 2 and q = 4)\n";
    std::cout << "=====================================================================================\n\n";

    // PART A: q = 2, k in {1, 2, 3, 4}, w in {2, 3, 4, 5, 6}
    std::cout << "=== TABLE 1: BINARY ALPHABET (q = 2), k in {1..4}, w in {2..6} ===\n";
    std::cout << std::left
              << std::setw(4) << "k"
              << std::setw(4) << "w"
              << std::setw(12) << "g_2(w,k)"
              << std::setw(12) << "g'_2(w,k)"
              << std::setw(13) << "d*_fwd-min"
              << std::setw(13) << "d*_fwd-loc"
              << std::setw(13) << "d*_can-T1"
              << std::setw(13) << "d*_can-T3"
              << std::setw(13) << "d*_can-T2"
              << std::setw(13) << "d*_can-T2A"
              << std::setw(13) << "d*_canloc-B"
              << std::setw(13) << "d*_canloc-A"
              << std::setw(13) << "d*_gen-loc"
              << "Notes\n";
    std::cout << std::string(158, '-') << "\n";

    for (int k = 1; k <= 4; ++k) {
        u64 Q_k = ipow(2, k);
        std::vector<int> id_orbits(Q_k);
        std::iota(id_orbits.begin(), id_orbits.end(), 0);
        auto can_orbs = build_canonical_orbits(2, k);

        for (int w = 2; w <= 6; ++w) {
            int ell = w + k - 1;

            Frac g = kille_g(2, w, k);
            Frac gp = kille_g_prime(2, w, k);

            // 1. Optimal forward minimizer via Subset DP
            auto fwd_min = solve_forward_minimizer_subset_dp(2, w, k, static_cast<int>(Q_k), id_orbits, TieMode::FWD_OR_T1);
            // Cross-verify optimal forward minimizer directly on (2w+k-2)-mer contexts!
            {
                std::vector<int> rnk(Q_k);
                for (size_t i = 0; i < Q_k; ++i) rnk[fwd_min.best_order[i]] = static_cast<int>(i);
                std::vector<int> f_pos;
                auto F = build_minimizer_scheme(2, w, k, id_orbits, rnk, TieMode::FWD_OR_T1, &f_pos);
                assert(is_forward_scheme(2, w, k, f_pos));
                Frac exact_ctx = eval_scheme_exact(2, w, k, F);
                assert(exact_ctx == fwd_min.density);
            }

            // 2. Optimal canonical minimizer T1 & T3 via Subset DP
            auto can_t1 = solve_forward_minimizer_subset_dp(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::FWD_OR_T1);
            auto can_t3 = solve_forward_minimizer_subset_dp(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T3_INNER);
            {
                std::vector<int> rnk(can_orbs.num_orbits);
                for (int i = 0; i < can_orbs.num_orbits; ++i) rnk[can_t3.best_order[i]] = i;
                std::vector<int> f_pos;
                auto F = build_minimizer_scheme(2, w, k, can_orbs.orbit_of_kmer, rnk, TieMode::T3_INNER, &f_pos);
                assert(is_forward_scheme(2, w, k, f_pos));
                assert(eval_scheme_exact(2, w, k, F) == can_t3.density);
            }

            // 3. Optimal canonical minimizer T2 & T2A via Exact Branch-and-Bound
            auto can_t2 = solve_canonical_minimizer_bnb(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T2_CANON, can_t3.best_order);
            auto can_t2a = solve_canonical_minimizer_bnb(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T2A_CANON, can_t2.best_order);

            // 4. Optimal forward local scheme (exact for ell <= 5, or when fwd_min already hits g'_2!)
            std::string s_fwd_loc = "-";
            Frac d_fwd_loc(0, 1);
            if (fwd_min.density == gp) {
                d_fwd_loc = gp;
                s_fwd_loc = frac_to_str(d_fwd_loc);
            } else if (ell <= 5) {
                u64 Q_B = ipow(2, w + k);
                int64_t seed_ch = static_cast<int64_t>((fwd_min.density.num * static_cast<i128>(Q_B)) / fwd_min.density.den);
                std::vector<int> best_fl;
                d_fwd_loc = solve_forward_local_exact(2, w, k, false, seed_ch, &best_fl);
                if (!best_fl.empty() && d_fwd_loc < fwd_min.density) {
                    assert(is_forward_scheme(2, w, k, best_fl));
                    assert(eval_forward_edges(2, w, k, best_fl) == d_fwd_loc);
                } else {
                    d_fwd_loc = fwd_min.density;
                }
                s_fwd_loc = frac_to_str(d_fwd_loc);
            }

            // 5. Optimal canonical local scheme Mode B & Mode A, and general non-forward local scheme
            std::string s_canloc_b = "-", s_canloc_a = "-", s_genloc = "-";
            Frac d_canloc_b(0, 1), d_canloc_a(0, 1), d_genloc(0, 1);
            bool have_canloc = false;
            if (ell <= 4 || (ell == 5 && w == 2)) {
                d_canloc_b = solve_local_scheme_bnb(2, w, k, LocalKind::CANON_MODE_B);
                d_canloc_a = solve_local_scheme_bnb(2, w, k, LocalKind::CANON_MODE_A);
                s_canloc_b = frac_to_str(d_canloc_b);
                s_canloc_a = frac_to_str(d_canloc_a);
                have_canloc = true;
            } else if (ell <= 5) {
                u64 Q_B = ipow(2, w + k);
                int64_t seed_ch = static_cast<int64_t>((can_t3.density.num * static_cast<i128>(Q_B)) / can_t3.density.den);
                std::vector<int> best_fcb;
                Frac d_fwd_can_b = solve_forward_local_exact(2, w, k, true, seed_ch, &best_fcb);
                if (best_fcb.empty() || can_t3.density < d_fwd_can_b) d_fwd_can_b = can_t3.density;
                Frac best_ub = std::min(can_t2.density, d_fwd_can_b);
                s_canloc_b = "<=" + frac_to_str(best_ub);
            }
            if (ell <= 4 || (ell == 5 && w == 2)) {
                d_genloc = solve_local_scheme_bnb(2, w, k, LocalKind::GENERAL);
                s_genloc = frac_to_str(d_genloc);
            }

            std::string notes;
            if (can_t2.density < fwd_min.density) notes += "[T2 < fwd-min!] ";
            if (can_t3.density < fwd_min.density) notes += "[T3 < fwd-min!] ";
            if (can_t2.density == fwd_min.density) notes += "[T2 == fwd-min] ";
            if (can_t2.density < gp) notes += "[T2 < g'!] ";
            if (have_canloc && d_canloc_b < fwd_min.density) notes += "[canlocB < fwd-min!] ";
            if (have_canloc && d_canloc_b < gp) notes += "[canlocB < g'!] ";
            if (have_canloc && d_canloc_a > d_canloc_b) notes += "[ModeA>B] ";

            std::cout << std::left
                      << std::setw(4) << k
                      << std::setw(4) << w
                      << std::setw(12) << frac_to_str(g)
                      << std::setw(12) << frac_to_str(gp)
                      << std::setw(13) << frac_to_str(fwd_min.density)
                      << std::setw(13) << s_fwd_loc
                      << std::setw(13) << frac_to_str(can_t1.density)
                      << std::setw(13) << frac_to_str(can_t3.density)
                      << std::setw(13) << frac_to_str(can_t2.density)
                      << std::setw(13) << frac_to_str(can_t2a.density)
                      << std::setw(13) << s_canloc_b
                      << std::setw(13) << s_canloc_a
                      << std::setw(13) << s_genloc
                      << notes << "\n";
        }
        std::cout << std::string(158, '-') << "\n";
    }

    // PART B: q = 2, k = 5 (16 canonical orbits -> exact T1 & T3 via 2^16 Subset DP, plus T2 B&B!)
    std::cout << "\n=== TABLE 2: BINARY ALPHABET (q = 2), k = 5 (16 canonical orbits!), w in {2..6} ===\n";
    {
        int k = 5;
        auto can_orbs = build_canonical_orbits(2, k);
        std::cout << "Canonical 5-mer orbits: " << can_orbs.num_orbits << "\n";
        for (int w = 2; w <= 6; ++w) {
            Frac g = kille_g(2, w, k);
            Frac gp = kille_g_prime(2, w, k);
            auto can_t1 = solve_forward_minimizer_subset_dp(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::FWD_OR_T1);
            auto can_t3 = solve_forward_minimizer_subset_dp(2, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T3_INNER);
            std::cout << "k=5, w=" << w
                      << " | g_2=" << std::setw(11) << frac_to_str(g)
                      << " | g'_2=" << std::setw(11) << frac_to_str(gp)
                      << " | d*_can-T1=" << std::setw(11) << frac_to_str(can_t1.density)
                      << " (" << std::fixed << std::setprecision(6) << frac_to_double(can_t1.density) << ")"
                      << " | d*_can-T3=" << std::setw(11) << frac_to_str(can_t3.density)
                      << " (" << frac_to_double(can_t3.density) << ")\n";
        }
    }

    // PART C: DNA ALPHABET (q = 4), k = 2 (16 2-mers, 10 canonical orbits: 10! = 3,628,800!)
    // Exact optimal forward minimizer (over ALL 16! = 2.09e13 orders via 2^16 Subset DP!)
    // vs Exact optimal canonical minimizer T1, T3 (2^10 Subset DP) and T2, T2A (Exact B&B over all 10! orders!)
    std::cout << "\n=== TABLE 3: DNA ALPHABET (q = 4), k = 2 (16 2-mers, 10 canonical orbits), w in {2..6} ===\n";
    {
        int q = 4, k = 2;
        u64 Q_k = 16;
        std::vector<int> id_orbits(Q_k);
        std::iota(id_orbits.begin(), id_orbits.end(), 0);
        auto can_orbs = build_canonical_orbits(q, k);
        std::cout << "DNA 2-mer canonical orbits (" << can_orbs.num_orbits << "): ";
        for (int i = 0; i < can_orbs.num_orbits; ++i) {
            auto [a, b] = can_orbs.orbit_reps[i];
            std::cout << i << ":{" << decode_word(a, q, k);
            if (b != a) std::cout << "," << decode_word(b, q, k);
            std::cout << "} ";
        }
        std::cout << "\n\n";

        std::cout << std::left
                  << std::setw(4) << "w"
                  << std::setw(15) << "g_4(w,2)"
                  << std::setw(15) << "g'_4(w,2)"
                  << std::setw(18) << "d*_fwd-min (16!)"
                  << std::setw(18) << "d*_can-T1 (10!)"
                  << std::setw(18) << "d*_can-T3 (10!)"
                  << std::setw(18) << "d*_can-T2 (10!)"
                  << std::setw(18) << "d*_can-T2A"
                  << "BnB_nodes / Comparison\n";
        std::cout << std::string(155, '-') << "\n";

        for (int w = 2; w <= 6; ++w) {
            Frac g = kille_g(q, w, k);
            Frac gp = kille_g_prime(q, w, k);

            auto fwd_min = solve_forward_minimizer_subset_dp(q, w, k, 16, id_orbits, TieMode::FWD_OR_T1);
            auto can_t1 = solve_forward_minimizer_subset_dp(q, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::FWD_OR_T1);
            auto can_t3 = solve_forward_minimizer_subset_dp(q, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T3_INNER);
            auto can_t2 = solve_canonical_minimizer_bnb(q, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T2_CANON, can_t3.best_order);
            auto can_t2a = solve_canonical_minimizer_bnb(q, w, k, can_orbs.num_orbits, can_orbs.orbit_of_kmer, TieMode::T2A_CANON, can_t2.best_order);

            // Cross-verify on exact (2w+k-2)-mer contexts for w <= 5 (4^10 = 1,048,576 contexts)
            if (w <= 5) {
                std::vector<int> rnk_fwd(16);
                for (int i = 0; i < 16; ++i) rnk_fwd[fwd_min.best_order[i]] = i;
                assert(eval_scheme_exact(q, w, k, build_minimizer_scheme(q, w, k, id_orbits, rnk_fwd, TieMode::FWD_OR_T1)) == fwd_min.density);

                std::vector<int> rnk_t2(can_orbs.num_orbits);
                for (int i = 0; i < can_orbs.num_orbits; ++i) rnk_t2[can_t2.best_order[i]] = i;
                assert(eval_scheme_exact(q, w, k, build_minimizer_scheme(q, w, k, can_orbs.orbit_of_kmer, rnk_t2, TieMode::T2_CANON)) == can_t2.density);
            }

            std::string cmp;
            if (can_t2.density < fwd_min.density) cmp = "T2 BEATS fwd-min!";
            else if (can_t2.density == fwd_min.density) cmp = "T2 == fwd-min";
            else cmp = "Delta(T2-fwd) = +" + frac_to_str(can_t2.density - fwd_min.density);

            std::cout << std::left
                      << std::setw(4) << w
                      << std::setw(15) << frac_to_str(g)
                      << std::setw(15) << frac_to_str(gp)
                      << std::setw(18) << frac_to_str(fwd_min.density)
                      << std::setw(18) << frac_to_str(can_t1.density)
                      << std::setw(18) << frac_to_str(can_t3.density)
                      << std::setw(18) << frac_to_str(can_t2.density)
                      << std::setw(18) << frac_to_str(can_t2a.density)
                      << "nodes=" << can_t2.nodes_visited << " | " << cmp << "\n";

            std::cout << "    Best T2 order (w=" << w << "): ";
            for (int idx : can_t2.best_order) {
                auto [a, b] = can_orbs.orbit_reps[idx];
                std::cout << decode_word(a, q, k);
                if (b != a) std::cout << "/" << decode_word(b, q, k);
                std::cout << " ";
            }
            std::cout << " [d_T2=" << std::fixed << std::setprecision(6) << frac_to_double(can_t2.density)
                      << ", d_fwd=" << frac_to_double(fwd_min.density)
                      << ", d_T3=" << frac_to_double(can_t3.density) << "]\n";
        }
    }

    // PART D: DNA ALPHABET (q = 4), k = 3 (64 3-mers, 32 canonical orbits), w in {2..5}
    // Uses Mykkeltveit / rc-MDS priority initialization + exact rational steepest-descent swap/insert optimization!
    std::cout << "\n=== TABLE 4: DNA ALPHABET (q = 4), k = 3 (64 3-mers, 32 canonical orbits), w in {2..5} ===\n";
    {
        int q = 4, k = 3;
        u64 Q_k = 64;
        std::vector<int> id_orbits(Q_k);
        std::iota(id_orbits.begin(), id_orbits.end(), 0);
        auto can_orbs = build_canonical_orbits(q, k);

        // Compute classical Mykkeltveit priority for 64 3-mers and double-wedge priority for 32 canonical orbits
        static const double PI = std::acos(-1.0);
        auto z_val = [&](u64 x) {
            static const int tbl[4] = {+1, +3, -3, -1};
            int d2 = x % 4, d1 = (x / 4) % 4, d0 = (x / 16) % 4;
            int ds[3] = {d0, d1, d2};
            std::complex<double> s(0.0, 0.0);
            for (int j = 0; j < 3; ++j) {
                double ang = PI * (2 * j + 1) / 3.0;
                s += static_cast<double>(tbl[ds[j]]) * std::complex<double>(std::cos(ang), std::sin(ang));
            }
            return s;
        };

        std::vector<int> seed_fwd(64);
        std::iota(seed_fwd.begin(), seed_fwd.end(), 0);
        std::sort(seed_fwd.begin(), seed_fwd.end(), [&](int a, int b) {
            auto za = z_val(a), zb = z_val(b);
            bool ma = (std::abs(za) < 1e-9) || (std::atan2(za.imag(), za.real()) > -PI/3.0 + 1e-9 && std::atan2(za.imag(), za.real()) <= PI/3.0 + 1e-9);
            bool mb = (std::abs(zb) < 1e-9) || (std::atan2(zb.imag(), zb.real()) > -PI/3.0 + 1e-9 && std::atan2(zb.imag(), zb.real()) <= PI/3.0 + 1e-9);
            if (ma != mb) return ma > mb;
            return std::abs(za) < std::abs(zb);
        });

        std::vector<int> seed_can(32);
        std::iota(seed_can.begin(), seed_can.end(), 0);
        std::sort(seed_can.begin(), seed_can.end(), [&](int oa, int ob) {
            u64 xa = can_orbs.orbit_reps[oa].first;
            u64 xb = can_orbs.orbit_reps[ob].first;
            auto za = z_val(xa), zb = z_val(xb);
            double aa = std::min(std::abs(std::atan2(za.imag(), za.real())), std::abs(PI - std::abs(std::atan2(za.imag(), za.real()))));
            double ab = std::min(std::abs(std::atan2(zb.imag(), zb.real())), std::abs(PI - std::abs(std::atan2(zb.imag(), zb.real()))));
            bool za0 = std::abs(za) < 1e-9, zb0 = std::abs(zb) < 1e-9;
            if (za0 != zb0) return za0 > zb0;
            return aa < ab;
        });

        auto optimize_order = [&](int n, const std::vector<int>& orb_map, TieMode mode, int w, std::vector<int> init_ord, int restarts) {
            bool use_fast_edges = (mode == TieMode::FWD_OR_T1 || mode == TieMode::T3_INNER);
            auto eval_ord = [&](const std::vector<int>& ord) -> Frac {
                std::vector<int> rnk(n);
                for (int i = 0; i < n; ++i) rnk[ord[i]] = i;
                if (use_fast_edges) {
                    std::vector<int> f_pos;
                    build_minimizer_scheme(q, w, k, orb_map, rnk, mode, &f_pos);
                    return eval_forward_edges(q, w, k, f_pos);
                } else {
                    auto F = build_minimizer_scheme(q, w, k, orb_map, rnk, mode);
                    return eval_scheme_exact(q, w, k, F);
                }
            };

            std::mt19937 rng(424242U + static_cast<unsigned>(w * 10 + static_cast<int>(mode)));
            std::vector<int> best_ord = init_ord;
            Frac best_d = eval_ord(best_ord);

            for (int r = 0; r < restarts; ++r) {
                std::vector<int> cur = init_ord;
                if (r > 0) std::shuffle(cur.begin(), cur.end(), rng);
                Frac cur_d = eval_ord(cur);
                bool improved = true;
                while (improved) {
                    improved = false;
                    for (int i = 0; i < n; ++i) {
                        for (int j = i + 1; j < n; ++j) {
                            std::swap(cur[i], cur[j]);
                            Frac d = eval_ord(cur);
                            if (d < cur_d) {
                                cur_d = d;
                                improved = true;
                            } else {
                                std::swap(cur[i], cur[j]);
                            }
                        }
                    }
                }
                if (cur_d < best_d) {
                    best_d = cur_d;
                    best_ord = cur;
                }
            }
            return std::make_pair(best_d, best_ord);
        };

        std::cout << std::left
                  << std::setw(4) << "w"
                  << std::setw(16) << "g'_4(w,3)"
                  << std::setw(22) << "ub_fwd-min (64)"
                  << std::setw(22) << "ub_can-T1 (32)"
                  << std::setw(22) << "ub_can-T3 (32)"
                  << std::setw(22) << "ub_can-T2 (32)"
                  << "Comparison (decimal)\n";
        std::cout << std::string(138, '-') << "\n";

        for (int w = 2; w <= 5; ++w) {
            Frac gp = kille_g_prime(q, w, k);
            int r_fwd = (w <= 3) ? 4 : 2;
            int r_can = (w <= 3) ? 8 : ((w == 4) ? 3 : 1);
            auto [d_fwd, o_fwd] = optimize_order(64, id_orbits, TieMode::FWD_OR_T1, w, seed_fwd, r_fwd);
            auto [d_t1, o_t1]   = optimize_order(32, can_orbs.orbit_of_kmer, TieMode::FWD_OR_T1, w, seed_can, r_can * 2);
            auto [d_t3, o_t3]   = optimize_order(32, can_orbs.orbit_of_kmer, TieMode::T3_INNER, w, o_t1, r_can * 2);
            auto [d_t2, o_t2]   = optimize_order(32, can_orbs.orbit_of_kmer, TieMode::T2_CANON, w, o_t3, r_can);

            std::cout << std::left
                      << std::setw(4) << w
                      << std::setw(16) << frac_to_str(gp)
                      << std::setw(22) << frac_to_str(d_fwd)
                      << std::setw(22) << frac_to_str(d_t1)
                      << std::setw(22) << frac_to_str(d_t3)
                      << std::setw(22) << frac_to_str(d_t2)
                      << std::fixed << std::setprecision(6)
                      << "fwd=" << frac_to_double(d_fwd)
                      << ", T1=" << frac_to_double(d_t1)
                      << ", T3=" << frac_to_double(d_t3)
                      << ", T2=" << frac_to_double(d_t2) << "\n";
        }
    }

    auto t_end = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "\nCompleted exact density sweep in " << std::fixed << std::setprecision(3) << secs << " s.\n";
    return 0;
}
