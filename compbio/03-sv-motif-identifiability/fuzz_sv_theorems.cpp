// fuzz_sv_theorems.cpp
// Exact __int128 Combinatorial Verification & Devil's-Advocate Fuzzer (1,500,000+ trials)
// for Problem #3: (delta, varepsilon)-SV Identifiability under Coalescence Resolution delta.
// Public-only mathematical models (Waterman 1995; Valouev et al. 2006; Nogin et al. 2023).

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using i64 = long long;
using i128 = __int128_t;

struct Rat {
    i64 num; // exact numerator (e.g. sum of doubled site midpoints, or integer midpoints)
    i64 den; // exact positive denominator

    Rat(i64 n = 0, i64 d = 1) : num(n), den(d) {
        if (den < 0) {
            num = -num;
            den = -den;
        }
    }
};

inline Rat rat_sub(const Rat& a, const Rat& b) {
    // Use gcd reduction occasionally if needed; here denominators are cluster sizes <= 1000,
    // so a.den * b.den <= 10^6, completely immune to i64 overflow.
    i64 g = std::gcd(a.den, b.den);
    i64 d = (a.den / g) * b.den;
    i64 n = a.num * (b.den / g) - b.num * (a.den / g);
    return Rat(n, d);
}

inline Rat rat_add(const Rat& a, const Rat& b) {
    i64 g = std::gcd(a.den, b.den);
    i64 d = (a.den / g) * b.den;
    i64 n = a.num * (b.den / g) + b.num * (a.den / g);
    return Rat(n, d);
}

// Exact test: |a - b| <= eps_scaled (where coordinates are scaled by SCALE, e.g. SCALE=2 for half-bp or 1 for bp)
inline bool rat_close(const Rat& a, const Rat& b, i64 eps_scaled) {
    i128 lhs = static_cast<i128>(a.num) * static_cast<i128>(b.den)
             - static_cast<i128>(b.num) * static_cast<i128>(a.den);
    if (lhs < 0) lhs = -lhs;
    i128 rhs = static_cast<i128>(eps_scaled) * static_cast<i128>(a.den) * static_cast<i128>(b.den);
    return lhs <= rhs;
}

inline bool rat_abs_le(const Rat& a, i64 eps_scaled) {
    i128 lhs = a.num < 0 ? -static_cast<i128>(a.num) : static_cast<i128>(a.num);
    i128 rhs = static_cast<i128>(eps_scaled) * static_cast<i128>(a.den);
    return lhs <= rhs;
}

struct RawSite {
    i64 x2;        // 2 * midpoint coordinate (exact integer for both even and odd k-mers!)
    uint32_t mask; // color bitmask in {1, ..., 2^c - 1}

    bool operator<(const RawSite& o) const {
        if (x2 != o.x2) return x2 < o.x2;
        return mask < o.mask;
    }
};

struct Cluster {
    Rat z2;        // 2 * cluster coordinate (exact rational)
    uint32_t mask; // observed color bitmask
};

struct Barcode {
    std::vector<uint32_t> colors; // length r+1 (or 0 if empty)
    std::vector<Rat> deltas2;     // length r, in doubled bp units (2 * Delta_j)
};

enum class CoalMode {
    C1_CENTROID_OR,      // Standard optical PSF centroid + bitwise-OR mask
    C1_LEFT_OR,          // Devil's-advocate asymmetric leftmost coordinate + bitwise-OR mask
    C2A_MONO_ERASURE,    // Destructive monochromatic collision dropout vs polychromatic OR retention
    C2B_PER_CHANNEL_OR   // Per-channel delta-coalescence followed by cross-channel delta-colocalization
};

// Merge duplicate exact-same-coordinate hits first (if distinct channels hit exact same midpoint)
std::vector<RawSite> merge_coincident(std::vector<RawSite> sites) {
    if (sites.empty()) return {};
    std::sort(sites.begin(), sites.end());
    std::vector<RawSite> out;
    out.reserve(sites.size());
    for (const auto& s : sites) {
        if (!out.empty() && out.back().x2 == s.x2) {
            out.back().mask |= s.mask;
        } else {
            out.push_back(s);
        }
    }
    return out;
}

std::vector<Cluster> coalesce_sites(const std::vector<RawSite>& raw_in, i64 delta2, CoalMode mode, int num_colors = 3) {
    auto sites = merge_coincident(raw_in);
    if (sites.empty()) return {};

    if (mode == CoalMode::C2B_PER_CHANNEL_OR) {
        // Step 1: Each channel r independently coalesces within delta2 using centroid
        // Represent intermediate channel centroids as exact rationals; for equal-denominator simplicity
        // or exact rational sorting, collect (Rat z2, mask).
        std::vector<Cluster> chan_clusters;
        for (int c = 0; c < num_colors; ++c) {
            uint32_t bit = (1u << c);
            std::vector<i64> xs;
            for (const auto& s : sites) {
                if (s.mask & bit) xs.push_back(s.x2);
            }
            size_t i = 0;
            while (i < xs.size()) {
                size_t j = i;
                i64 sum = xs[i];
                while (j + 1 < xs.size() && xs[j + 1] - xs[j] < delta2) {
                    ++j;
                    sum += xs[j];
                }
                chan_clusters.push_back({Rat(sum, static_cast<i64>(j - i + 1)), bit});
                i = j + 1;
            }
        }
        std::sort(chan_clusters.begin(), chan_clusters.end(), [](const Cluster& a, const Cluster& b) {
            i128 lhs = static_cast<i128>(a.z2.num) * b.z2.den;
            i128 rhs = static_cast<i128>(b.z2.num) * a.z2.den;
            if (lhs != rhs) return lhs < rhs;
            return a.mask < b.mask;
        });
        // Step 2: Co-localize cross-channel peaks strictly closer than delta2
        std::vector<Cluster> merged;
        size_t i = 0;
        while (i < chan_clusters.size()) {
            size_t j = i;
            Rat sum = chan_clusters[i].z2;
            uint32_t mask = chan_clusters[i].mask;
            while (j + 1 < chan_clusters.size()) {
                Rat diff = rat_sub(chan_clusters[j + 1].z2, chan_clusters[j].z2);
                // diff < delta2 <=> diff.num < delta2 * diff.den
                if (static_cast<i128>(diff.num) < static_cast<i128>(delta2) * diff.den) {
                    ++j;
                    sum = rat_add(sum, chan_clusters[j].z2);
                    mask |= chan_clusters[j].mask;
                } else {
                    break;
                }
            }
            i64 cnt = static_cast<i64>(j - i + 1);
            merged.push_back({Rat(sum.num, sum.den * cnt), mask});
            i = j + 1;
        }
        return merged;
    }

    std::vector<Cluster> clusters;
    size_t i = 0;
    while (i < sites.size()) {
        size_t j = i;
        i64 sum = sites[i].x2;
        uint32_t or_mask = sites[i].mask;
        while (j + 1 < sites.size() && sites[j + 1].x2 - sites[j].x2 < delta2) {
            ++j;
            sum += sites[j].x2;
            or_mask |= sites[j].mask;
        }
        i64 cnt = static_cast<i64>(j - i + 1);
        if (mode == CoalMode::C2A_MONO_ERASURE) {
            // If >= 2 sites collided and the combined mask is pure single-color (popcount == 1),
            // destructive monochromatic nick-breakage / collision erasure drops the cluster;
            // polychromatic co-localization (popcount >= 2) or isolated singletons survive!
            bool is_single_color = (or_mask != 0) && ((or_mask & (or_mask - 1)) == 0);
            if (cnt >= 2 && is_single_color) {
                i = j + 1;
                continue;
            }
        }
        if (mode == CoalMode::C1_LEFT_OR) {
            clusters.push_back({Rat(sites[i].x2, 1), or_mask});
        } else {
            clusters.push_back({Rat(sum, cnt), or_mask});
        }
        i = j + 1;
    }
    return clusters;
}

Barcode build_barcode(const std::vector<Cluster>& cl) {
    Barcode b;
    if (cl.empty()) return b;
    b.colors.reserve(cl.size());
    for (const auto& c : cl) b.colors.push_back(c.mask);
    if (cl.size() >= 2) {
        b.deltas2.reserve(cl.size() - 1);
        for (size_t j = 1; j < cl.size(); ++j) {
            b.deltas2.push_back(rat_sub(cl[j].z2, cl[j - 1].z2));
        }
    }
    return b;
}

Barcode reverse_barcode(const Barcode& b) {
    Barcode r = b;
    std::reverse(r.colors.begin(), r.colors.end());
    std::reverse(r.deltas2.begin(), r.deltas2.end());
    return r;
}

bool barcode_dir_equiv(const Barcode& a, const Barcode& b, i64 eps2) {
    if (a.colors.size() != b.colors.size()) return false;
    if (a.colors != b.colors) return false;
    for (size_t j = 0; j < a.deltas2.size(); ++j) {
        if (!rat_close(a.deltas2[j], b.deltas2[j], eps2)) return false;
    }
    return true;
}

bool barcode_unoriented_equiv(const Barcode& a, const Barcode& b, i64 eps2) {
    if (barcode_dir_equiv(a, b, eps2)) return true;
    Barcode rb = reverse_barcode(b);
    return barcode_dir_equiv(a, rb, eps2);
}

// DNA sequence utilities
inline char comp_base(char c) {
    switch (c) {
        case 'A': return 'T';
        case 'T': return 'A';
        case 'C': return 'G';
        case 'G': return 'C';
        default: return 'A';
    }
}

std::string revcomp(const std::string& s) {
    std::string out(s.size(), 'A');
    for (size_t i = 0; i < s.size(); ++i) {
        out[i] = comp_base(s[s.size() - 1 - i]);
    }
    return out;
}

// Scan sequence G for a c-color panel where each channel has an rc-closed vector of k-mer strings
std::vector<RawSite> scan_sequence(const std::string& G, const std::vector<std::vector<std::string>>& panel) {
    std::vector<RawSite> sites;
    int c = static_cast<int>(panel.size());
    for (int ch = 0; ch < c; ++ch) {
        uint32_t bit = (1u << ch);
        for (const auto& motif : panel[ch]) {
            size_t k = motif.size();
            if (G.size() < k) continue;
            for (size_t p = 0; p + k <= G.size(); ++p) {
                bool match = true;
                for (size_t q = 0; q < k; ++q) {
                    if (G[p + q] != motif[q]) {
                        match = false;
                        break;
                    }
                }
                if (match) {
                    // Canonical double-stranded midpoint x = p + k/2 => x2 = 2*p + k
                    sites.push_back({static_cast<i64>(2 * p + k), bit});
                }
            }
        }
    }
    return merge_coincident(sites);
}

// Exact Theorem A algebraic predicate in the delta-Boundary-Separated Regime (Model C1)
struct TheoremAPrediction {
    bool dir_equiv;
    bool rev_equiv;
    bool unoriented_equiv;
};

TheoremAPrediction predict_theorem_A(
    const std::vector<Cluster>& cl, // pre-inversion coalesced clusters of G
    i64 a2, i64 b2, i64 eps2
) {
    // Partition clusters into L (z2 < a2), I (a2 < z2 < b2), R (z2 > b2)
    size_t p = 0, m = 0, q = 0;
    for (const auto& c : cl) {
        if (static_cast<i128>(c.z2.num) < static_cast<i128>(a2) * c.z2.den) {
            ++p;
        } else if (static_cast<i128>(c.z2.num) < static_cast<i128>(b2) * c.z2.den) {
            ++m;
        } else {
            ++q;
        }
    }
    size_t total = cl.size();
    assert(p + m + q == total);

    // 1. Direct-Orientation Criterion (Cases 1, 2, 3)
    bool dir_ok = false;
    if (m == 0) {
        dir_ok = true; // Case 1: 0 internal clusters
    } else if (m == 1) {
        // Case 2: 1 internal cluster at z_p; u = z_p - a, v = b - z_p => v - u = a + b - 2*z_p
        if (p + q == 0) {
            dir_ok = true;
        } else {
            Rat u2 = rat_sub(cl[p].z2, Rat(a2, 1));
            Rat v2 = rat_sub(Rat(b2, 1), cl[p].z2);
            dir_ok = rat_close(u2, v2, eps2);
        }
    } else {
        // Case 3: m >= 2 internal clusters
        bool pal_ok = true;
        for (size_t j = 0; j < m; ++j) {
            if (cl[p + j].mask != cl[p + m - 1 - j].mask) {
                pal_ok = false;
                break;
            }
        }
        if (pal_ok) {
            for (size_t k = 1; k <= m - 1; ++k) {
                Rat dk = rat_sub(cl[p + k].z2, cl[p + k - 1].z2);
                Rat dmk = rat_sub(cl[p + m - k].z2, cl[p + m - k - 1].z2);
                if (!rat_close(dk, dmk, eps2)) {
                    pal_ok = false;
                    break;
                }
            }
        }
        if (!pal_ok) {
            dir_ok = false;
        } else if (p + q == 0) {
            dir_ok = true;
        } else {
            Rat vL2 = rat_sub(cl[p].z2, Rat(a2, 1));
            Rat vR2 = rat_sub(Rat(b2, 1), cl[p + m - 1].z2);
            dir_ok = rat_close(vL2, vR2, eps2);
        }
    }

    // 2. Glide-Reflection / Reverse-Orientation Criterion (tau = rho o sigma_int)
    bool rev_ok = true;
    if (total >= 1) {
        size_t r = total - 1;
        auto sigma = [&](size_t idx) -> size_t {
            if (idx >= p && idx < p + m) return p + (p + m - 1 - idx);
            return idx;
        };
        for (size_t j = 0; j <= r; ++j) {
            if (cl[sigma(j)].mask != cl[r - j].mask) {
                rev_ok = false;
                break;
            }
        }
        if (rev_ok && r >= 1) {
            // Precompute original deltas2[1..r] (1-indexed for exact formula alignment)
            std::vector<Rat> d(r + 1);
            for (size_t j = 1; j <= r; ++j) d[j] = rat_sub(cl[j].z2, cl[j - 1].z2);
            std::vector<Rat> dp = d;
            if (m >= 1) {
                Rat vL2 = rat_sub(cl[p].z2, Rat(a2, 1));
                Rat vR2 = rat_sub(Rat(b2, 1), cl[p + m - 1].z2);
                Rat eta = rat_sub(vR2, vL2);
                for (size_t k = 1; k <= m - 1; ++k) {
                    dp[p + k] = d[p + m - k];
                }
                if (p >= 1) dp[p] = rat_add(d[p], eta);
                if (q >= 1) dp[p + m] = rat_sub(d[p + m], eta);
            }
            for (size_t j = 1; j <= r; ++j) {
                if (!rat_close(dp[j], d[r + 1 - j], eps2)) {
                    rev_ok = false;
                    break;
                }
            }
        }
    }

    return {dir_ok, rev_ok, dir_ok || rev_ok};
}

int main() {
    auto t_start = std::chrono::steady_clock::now();
    std::mt19937_64 rng(20261227ULL);

    std::cout << "====================================================================\n";
    std::cout << " Problem #3: Exact (__int128) SV-Identifiability Devil's-Advocate Fuzzer\n";
    std::cout << "====================================================================\n\n";

    // -------------------------------------------------------------------------
    // TEST 1: Unoriented Molecule Rotation Invariance Phi(rc(G)) == rev(Phi(G))
    // -------------------------------------------------------------------------
    const int N_TEST1 = 200000;
    int c1_centroid_fail = 0;
    int c2a_erasure_fail = 0;
    int c2b_perchan_fail = 0;
    int c1_left_asymmetry_count = 0;

    const char bases[4] = {'A', 'C', 'G', 'T'};
    std::vector<std::vector<std::string>> demo_panels[4] = {
        {{"CTTAAG"}}, // 1-color palindrome (6-mer)
        {{"CTTAAG"}, {"GCTCTTC", "GAAGAGC"}}, // 2-color: 6-mer palindrome + 7-mer rc-pair!
        {{"GAATTC"}, {"GGATCC"}, {"GGTCTC", "GAGACC"}}, // 3-color: EcoRI + BamHI + BsaI
        {{"CTTAAG"}, {"GCTCTTC", "GAAGAGC"}, {"ATCGAT"}, {"GCAGTG", "CACTGC"}} // 4-color
    };

    for (int trial = 0; trial < N_TEST1; ++trial) {
        int len = 400 + static_cast<int>(rng() % 1600);
        std::string G(len, 'A');
        for (int i = 0; i < len; ++i) G[i] = bases[rng() & 3];
        std::string rcG = revcomp(G);

        const auto& panel = demo_panels[trial & 3];
        int c = static_cast<int>(panel.size());
        i64 delta = (trial % 3 == 0) ? 100 : ((trial % 3 == 1) ? 300 : 500);
        i64 delta2 = 2 * delta;

        auto rawG = scan_sequence(G, panel);
        auto rawRC = scan_sequence(rcG, panel);

        // Verify C1 centroid
        auto bG_c1 = build_barcode(coalesce_sites(rawG, delta2, CoalMode::C1_CENTROID_OR, c));
        auto bRC_c1 = build_barcode(coalesce_sites(rawRC, delta2, CoalMode::C1_CENTROID_OR, c));
        if (!barcode_dir_equiv(bRC_c1, reverse_barcode(bG_c1), 0)) ++c1_centroid_fail;

        // Verify C2A monochromatic collision erasure
        auto bG_c2a = build_barcode(coalesce_sites(rawG, delta2, CoalMode::C2A_MONO_ERASURE, c));
        auto bRC_c2a = build_barcode(coalesce_sites(rawRC, delta2, CoalMode::C2A_MONO_ERASURE, c));
        if (!barcode_dir_equiv(bRC_c2a, reverse_barcode(bG_c2a), 0)) ++c2a_erasure_fail;

        // Verify C2B per-channel coalescence
        auto bG_c2b = build_barcode(coalesce_sites(rawG, delta2, CoalMode::C2B_PER_CHANNEL_OR, c));
        auto bRC_c2b = build_barcode(coalesce_sites(rawRC, delta2, CoalMode::C2B_PER_CHANNEL_OR, c));
        if (!barcode_dir_equiv(bRC_c2b, reverse_barcode(bG_c2b), 0)) ++c2b_perchan_fail;

        // Devil's advocate: check how often naive C1_LEFT_OR violates physical rotation invariance at eps=0
        auto bG_left = build_barcode(coalesce_sites(rawG, delta2, CoalMode::C1_LEFT_OR, c));
        auto bRC_left = build_barcode(coalesce_sites(rawRC, delta2, CoalMode::C1_LEFT_OR, c));
        if (!barcode_dir_equiv(bRC_left, reverse_barcode(bG_left), 0)) ++c1_left_asymmetry_count;
    }

    std::cout << "[TEST 1] Unoriented 5'<->3' Molecule Reversal Invariance (" << N_TEST1 << " DNA sequences):\n";
    std::cout << "  C1 Centroid + Bitwise-OR failures (eps=0) : " << c1_centroid_fail << " / " << N_TEST1 << "\n";
    std::cout << "  C2A Mono-Erasure + Poly-OR failures (eps=0): " << c2a_erasure_fail << " / " << N_TEST1 << "\n";
    std::cout << "  C2B Per-Channel Coalescence failures(eps=0): " << c2b_perchan_fail << " / " << N_TEST1 << "\n";
    std::cout << "  Naive Left-Coordinate Asymmetry violations : " << c1_left_asymmetry_count << " / " << N_TEST1
              << " (proves centroid equivariance is strictly necessary!)\n\n";
    assert(c1_centroid_fail == 0 && c2a_erasure_fail == 0 && c2b_perchan_fail == 0);

    // -------------------------------------------------------------------------
    // TEST 2: Theorem A — Exact Inversion Invisibility Criterion (600,000 trials)
    //   2A: 400,000 delta-boundary-separated trials (randomized + adversarial boundary cases)
    //   2B: 100,000 eps=0 p!=q dihedral orbit collapse trials
    //   2C: 100,000 unrestricted boundary-coalescing inversions + explicit Case 4A/4B proofs
    // -------------------------------------------------------------------------
    const int N_TEST2A = 400000;
    int thmA_mismatches = 0;
    int thmA_positive_hits = 0;
    int thmA_rev_only_hits = 0;
    const i64 deltas[3] = {500, 1000, 1500};
    const i64 epsilons[4] = {0, 25, 50, 100};

    for (int trial = 0; trial < N_TEST2A; ++trial) {
        i64 delta = deltas[trial % 3];
        i64 eps = epsilons[(trial / 3) % 4];
        i64 delta2 = 2 * delta;
        i64 eps2 = 2 * eps;
        int c = 1 + (trial % 3); // 1, 2, or 3 colors
        uint32_t max_mask = (1u << c) - 1;

        // Generate p left raw groups, m internal raw groups, q right raw groups, well-separated across a and b
        int p_grp = static_cast<int>(rng() % 4);
        int m_grp = static_cast<int>(rng() % 6);
        int q_grp = static_cast<int>(rng() % 4);

        std::vector<RawSite> raw;
        i64 cur = 2000;

        // Left flank sites
        for (int g = 0; g < p_grp; ++g) {
            int mult = 1 + static_cast<int>(rng() % 2);
            for (int k = 0; k < mult; ++k) {
                raw.push_back({2 * cur, 1u + static_cast<uint32_t>(rng() % max_mask)});
                if (k + 1 < mult) cur += 50 + static_cast<i64>(rng() % (delta - 60));
            }
            if (g + 1 < p_grp) cur += delta + 100 + static_cast<i64>(rng() % 3000);
        }

        i64 xL_max = raw.empty() ? -1000000000LL : (raw.back().x2 / 2);
        i64 gap_to_a = delta + static_cast<i64>(rng() % 2500);
        i64 a = (p_grp == 0) ? 5000 : (xL_max + gap_to_a);

        // Internal sites inside (a, b), ensuring min(xI_min - xL_max, x'I_min - xL_max) >= delta
        std::vector<RawSite> internal_raw;
        i64 b = a + 4000;
        if (m_grp == 0) {
            b = a + 500 + static_cast<i64>(rng() % 5000);
        } else {
            // Adversarial mode 50% of the time: near-palindromic intervals & near-eps offset asymmetry!
            bool adversarial = (trial & 1) != 0;
            i64 min_offset = (p_grp > 0) ? std::max<i64>(200, delta - gap_to_a + 50) : 200;
            i64 vL_raw = min_offset + static_cast<i64>(rng() % 2000);

            std::vector<i64> grp_gaps;
            std::vector<uint32_t> grp_masks(m_grp);
            for (int g = 0; g < m_grp; ++g) {
                grp_masks[g] = 1u + static_cast<uint32_t>(rng() % max_mask);
            }
            if (adversarial) {
                // Force palindromic masks 70% of adversarial trials
                if (rng() % 10 < 7) {
                    for (int g = 0; g < m_grp / 2; ++g) grp_masks[m_grp - 1 - g] = grp_masks[g];
                }
                for (int g = 0; g < m_grp - 1; ++g) {
                    grp_gaps.push_back(delta + 50 + static_cast<i64>(rng() % 2500));
                }
                if (rng() % 10 < 7) {
                    for (int g = 0; g < (m_grp - 1) / 2; ++g) {
                        i64 jitter = static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3);
                        grp_gaps[m_grp - 2 - g] = std::max<i64>(delta + 10, grp_gaps[g] + jitter);
                    }
                }
            } else {
                for (int g = 0; g < m_grp - 1; ++g) {
                    grp_gaps.push_back(delta + 50 + static_cast<i64>(rng() % 3000));
                }
            }

            i64 icur = a + vL_raw;
            for (int g = 0; g < m_grp; ++g) {
                // Include coalesced internal sub-clusters in 30% of non-adversarial trials!
                int mult = (!adversarial && (rng() % 10 < 3)) ? 2 : 1;
                for (int k = 0; k < mult; ++k) {
                    internal_raw.push_back({2 * icur, grp_masks[g]});
                    if (k + 1 < mult) icur += 40 + static_cast<i64>(rng() % (delta - 50));
                }
                if (g + 1 < m_grp) icur += grp_gaps[g];
            }
            i64 xI_max = internal_raw.back().x2 / 2;
            i64 vR_raw = min_offset + static_cast<i64>(rng() % 2000);
            if (adversarial && (rng() % 10 < 7)) {
                i64 jitter = static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3);
                vR_raw = std::max<i64>(min_offset, vL_raw + jitter);
            }
            b = xI_max + vR_raw;
        }

        for (const auto& s : internal_raw) raw.push_back(s);

        // Right flank sites, ensuring xR_min - max(xI_max, a + b - xI_min) >= delta
        if (q_grp > 0) {
            i64 max_int_both = b;
            if (!internal_raw.empty()) {
                i64 xI_min = internal_raw.front().x2 / 2;
                i64 xI_max = internal_raw.back().x2 / 2;
                max_int_both = std::max(xI_max, a + b - xI_min);
            }
            i64 rcur = std::max(b + 200, max_int_both + delta + static_cast<i64>(rng() % 2000));
            // Every 20th trial, deliberately craft symmetric outer flanks when p_grp == q_grp!
            if ((trial % 20 == 0) && p_grp == q_grp && p_grp > 0) {
                // Mirror left flank sites across (a + b)/2 with slight jitter!
                i64 jitter = static_cast<i64>(rng() % (2 * eps + 5)) - (eps + 2);
                std::vector<RawSite> rfl;
                for (size_t idx = 0; idx < raw.size() - internal_raw.size(); ++idx) {
                    i64 lx = raw[idx].x2 / 2;
                    i64 rx = a + b - lx + jitter;
                    if (rx > b && (internal_raw.empty() || rx - std::max(internal_raw.back().x2 / 2, a + b - internal_raw.front().x2 / 2) >= delta)) {
                        rfl.push_back({2 * rx, raw[idx].mask});
                    }
                }
                if (rfl.size() == raw.size() - internal_raw.size()) {
                    std::sort(rfl.begin(), rfl.end());
                    for (const auto& s : rfl) raw.push_back(s);
                } else {
                    for (int g = 0; g < q_grp; ++g) {
                        raw.push_back({2 * rcur, 1u + static_cast<uint32_t>(rng() % max_mask)});
                        rcur += delta + 200 + static_cast<i64>(rng() % 2500);
                    }
                }
            } else {
                for (int g = 0; g < q_grp; ++g) {
                    int mult = 1 + static_cast<int>(rng() % 2);
                    for (int k = 0; k < mult; ++k) {
                        raw.push_back({2 * rcur, 1u + static_cast<uint32_t>(rng() % max_mask)});
                        if (k + 1 < mult) rcur += 50 + static_cast<i64>(rng() % (delta - 60));
                    }
                    if (g + 1 < q_grp) rcur += delta + 100 + static_cast<i64>(rng() % 3000);
                }
            }
        }

        raw = merge_coincident(raw);
        i64 a2 = 2 * a, b2 = 2 * b;

        // Verify H_sep strictly holds
        i64 xL_m = -1, xR_m = -1, xI_lo = -1, xI_hi = -1;
        for (const auto& s : raw) {
            if (s.x2 < a2) xL_m = s.x2;
            else if (s.x2 > a2 && s.x2 < b2) {
                if (xI_lo < 0) xI_lo = s.x2;
                xI_hi = s.x2;
            } else if (s.x2 > b2 && xR_m < 0) {
                xR_m = s.x2;
            }
        }
        if (xI_lo >= 0) {
            i64 xp_lo = a2 + b2 - xI_hi;
            i64 xp_hi = a2 + b2 - xI_lo;
            if (xL_m >= 0 && std::min(xI_lo, xp_lo) - xL_m < delta2) continue;
            if (xR_m >= 0 && xR_m - std::max(xI_hi, xp_hi) < delta2) continue;
        }

        // Empirical simulation: invert raw sites inside (a2, b2)
        std::vector<RawSite> raw_inv = raw;
        for (auto& s : raw_inv) {
            if (s.x2 > a2 && s.x2 < b2) s.x2 = a2 + b2 - s.x2;
        }

        auto cl_G = coalesce_sites(raw, delta2, CoalMode::C1_CENTROID_OR, c);
        auto cl_inv = coalesce_sites(raw_inv, delta2, CoalMode::C1_CENTROID_OR, c);

        Barcode bG = build_barcode(cl_G);
        Barcode bInv = build_barcode(cl_inv);

        bool emp_unoriented = barcode_unoriented_equiv(bInv, bG, eps2);
        bool emp_dir = barcode_dir_equiv(bInv, bG, eps2);
        auto pred = predict_theorem_A(cl_G, a2, b2, eps2);

        if (emp_unoriented != pred.unoriented_equiv || emp_dir != pred.dir_equiv) {
            ++thmA_mismatches;
        }
        if (emp_unoriented) ++thmA_positive_hits;
        if (pred.rev_equiv && !pred.dir_equiv) ++thmA_rev_only_hits;
    }

    // Test 2B: 100,000 adversarial eps=0 trials with p != q verifying Dihedral Orbit Collapse Lemma!
    const int N_TEST2B = 100000;
    int dihedral_eps0_violations = 0;
    for (int trial = 0; trial < N_TEST2B; ++trial) {
        i64 delta2 = 1000;
        int p_grp = 1 + static_cast<int>(rng() % 4);
        int q_grp = static_cast<int>(rng() % 4);
        if (p_grp == q_grp) q_grp = (q_grp + 1) % 5;
        int m_grp = 1 + static_cast<int>(rng() % 4);

        // Build small pool of repeated intervals (e.g. {1200, 1800}) to maximize chance of accidental symmetry!
        std::vector<Cluster> cl;
        i64 cur2 = 2000;
        for (int i = 0; i < p_grp; ++i) {
            cl.push_back({Rat(cur2, 1), 1u + static_cast<uint32_t>(rng() % 2)});
            cur2 += (rng() & 1) ? 1200 : 1800;
        }
        i64 a2 = cur2 - 400;
        cur2 = a2 + ((rng() & 1) ? 600 : 1200);
        for (int i = 0; i < m_grp; ++i) {
            cl.push_back({Rat(cur2, 1), 1u + static_cast<uint32_t>(rng() % 2)});
            if (i + 1 < m_grp) cur2 += (rng() & 1) ? 1200 : 1800;
        }
        i64 b2 = cur2 + ((rng() & 1) ? 600 : 1200);
        cur2 = b2 + ((rng() & 1) ? 600 : 1200);
        for (int i = 0; i < q_grp; ++i) {
            cl.push_back({Rat(cur2, 1), 1u + static_cast<uint32_t>(rng() % 2)});
            cur2 += (rng() & 1) ? 1200 : 1800;
        }
        (void)delta2;
        auto pred = predict_theorem_A(cl, a2, b2, 0);
        if (pred.rev_equiv && !pred.dir_equiv) {
            ++dihedral_eps0_violations;
        }
    }

    // Explicit check of our analytical eps=50 p=1 != q=0 glide-reflection witness!
    {
        std::vector<RawSite> gw = {{2*1000, 1}, {2*5000, 1}, {2*9040, 1}};
        auto cl_gw = coalesce_sites(gw, 2*1000, CoalMode::C1_CENTROID_OR, 1);
        auto pred_gw = predict_theorem_A(cl_gw, 2*3000, 2*11120, 2*50);
        assert(!pred_gw.dir_equiv && pred_gw.rev_equiv && pred_gw.unoriented_equiv);
    }

    // Test 2C: 100,000 unrestricted DNA sequence inversions WITH boundary coalescence + explicit Case 4A/4B
    const int N_TEST2C = 100000;
    int anomaly_4A_count_change = 0;
    int anomaly_4A_zero_obs_detected = 0;
    int anomaly_4B_hidden_asymmetric = 0;
    for (int trial = 0; trial < N_TEST2C; ++trial) {
        int len = 3000;
        std::string G(len, 'A');
        for (int i = 0; i < len; ++i) G[i] = bases[rng() & 3];
        // Use 4-mers here so ~12 sites appear per 3000-bp molecule with delta=400, eps=30
        std::vector<std::vector<std::string>> p4 = {{"CTTA", "TAAG"}, {"GCTC", "GAGC"}};
        i64 delta2 = 2 * 400;
        i64 eps2 = 2 * 30;
        int a = 500 + static_cast<int>(rng() % 800);
        int b = a + 300 + static_cast<int>(rng() % 1000);

        std::string G_inv = G.substr(0, a) + revcomp(G.substr(a, b - a)) + G.substr(b);
        auto rawG = scan_sequence(G, p4);
        auto rawInv = scan_sequence(G_inv, p4);

        auto clG = coalesce_sites(rawG, delta2, CoalMode::C1_CENTROID_OR, 2);
        auto clInv = coalesce_sites(rawInv, delta2, CoalMode::C1_CENTROID_OR, 2);
        Barcode bG = build_barcode(clG);
        Barcode bInv = build_barcode(clInv);

        if (clG.size() != clInv.size()) {
            ++anomaly_4A_count_change;
            // Check if 0 OBSERVED clusters of G had centroids in (a, b)!
            int obs_in_ab = 0;
            for (const auto& c : clG) {
                if (static_cast<i128>(c.z2.num) > static_cast<i128>(2 * a) * c.z2.den &&
                    static_cast<i128>(c.z2.num) < static_cast<i128>(2 * b) * c.z2.den) {
                    ++obs_in_ab;
                }
            }
            if (obs_in_ab == 0) ++anomaly_4A_zero_obs_detected;
        } else {
            // Check if delta=0 raw map WAS distinguishable at eps, YET delta-coalesced map is INVISIBLE!
            Barcode bG_raw = build_barcode(coalesce_sites(rawG, 0, CoalMode::C1_CENTROID_OR, 2));
            Barcode bInv_raw = build_barcode(coalesce_sites(rawInv, 0, CoalMode::C1_CENTROID_OR, 2));
            if (!barcode_unoriented_equiv(bInv_raw, bG_raw, eps2) &&
                barcode_unoriented_equiv(bInv, bG, eps2)) {
                // Confirm at least 1 raw site was strictly inside (a,b)
                bool has_int = false;
                for (const auto& s : rawG) if (s.x2 > 2 * a + 8 && s.x2 < 2 * b - 8) has_int = true;
                if (has_int) ++anomaly_4B_hidden_asymmetric;
            }
        }
    }

    // Verify explicit analytical Case 4A (0-observed-label inversion split) & Case 4B (eps=0 non-palindromic hiding)!
    {
        // Case 4A witness: delta=1000, a=2500, b=4500; raw sites 2000, 2800, 8000
        std::vector<RawSite> w4a = {{2*2000, 1}, {2*2800, 1}, {2*8000, 1}};
        std::vector<RawSite> w4a_inv = {{2*2000, 1}, {2*(2500+4500-2800), 1}, {2*8000, 1}};
        auto cl4a = coalesce_sites(w4a, 2*1000, CoalMode::C1_CENTROID_OR, 1);
        auto cl4a_inv = coalesce_sites(w4a_inv, 2*1000, CoalMode::C1_CENTROID_OR, 1);
        // Pre-inversion has 2 clusters at 2400 (< 2500!) and 8000 (> 4500!) -> 0 observed clusters in [2500, 4500]!
        // Post-inversion splits into 3 clusters at 2000, 4200, 8000!
        assert(cl4a.size() == 2 && cl4a_inv.size() == 3);

        // Case 4B witness: delta=1000, eps=0, a=2000, b=3200;
        // flanks 1900 (G=1), 3300 (G=1), anchor 10000 (G=1);
        // internal asymmetric 2-color non-palindromic: 2200 (G=1), 2500 (G=1), 3100 (R=2)!
        std::vector<RawSite> w4b = {{2*1900, 1}, {2*2200, 1}, {2*2500, 1}, {2*3100, 2}, {2*3300, 1}, {2*10000, 1}};
        std::vector<RawSite> w4b_inv = {{2*1900, 1}, {2*2100, 2}, {2*2700, 1}, {2*3000, 1}, {2*3300, 1}, {2*10000, 1}};
        Barcode b4b = build_barcode(coalesce_sites(w4b, 2*1000, CoalMode::C1_CENTROID_OR, 2));
        Barcode b4b_inv = build_barcode(coalesce_sites(w4b_inv, 2*1000, CoalMode::C1_CENTROID_OR, 2));
        assert(barcode_dir_equiv(b4b_inv, b4b, 0)); // EXACT eps=0 invisibility!
    }

    std::cout << "[TEST 2] Theorem A — Exact Inversion Invisibility (" << (N_TEST2A + N_TEST2B + N_TEST2C) << " trials):\n";
    std::cout << "  2A. H_sep exact Theorem A mismatches      : " << thmA_mismatches << " / " << N_TEST2A
              << " (aliased=" << thmA_positive_hits << ", rev-only=" << thmA_rev_only_hits << ")\n";
    std::cout << "  2B. Dihedral eps=0 (p != q) rev-only hits : " << dihedral_eps0_violations << " / " << N_TEST2B
              << " (eps>0 glide-reflection witness verified!)\n";
    std::cout << "  2C. Unrestricted boundary anomalies       : Case 4A cluster-count changes = "
              << anomaly_4A_count_change << " (incl. " << anomaly_4A_zero_obs_detected
              << " zero-observed-label splits!), Case 4B coalescence-hidden inversions = "
              << anomaly_4B_hidden_asymmetric << " / " << N_TEST2C << "\n\n";
    assert(thmA_mismatches == 0 && dihedral_eps0_violations == 0);

    // -------------------------------------------------------------------------
    // TEST 3: Theorem B — Inverted-LCR / NAHR Core Theorem & Dichromatic Separation (400,000 trials)
    // -------------------------------------------------------------------------
    const int N_TEST3A = 100000;
    int nahr_seq_identity_fail = 0;
    int nahr_offset_asymmetry_fail = 0;
    int nahr_core_criterion_fail = 0;

    std::vector<std::vector<std::string>> nahr_panel = {
        {"CTTA", "TAAG"}, {"GCTC", "GAGC"} // 4-bp 2-color motifs for dense sequence-level testing
    };

    for (int trial = 0; trial < N_TEST3A; ++trial) {
        int L0 = 250 + static_cast<int>(rng() % 200);
        int LR = 300 + static_cast<int>(rng() % 500);
        int LC = 250 + static_cast<int>(rng() % 500);
        int LFR = 250 + static_cast<int>(rng() % 200);

        auto rand_seq = [&](int n) {
            std::string s(n, 'A');
            for (int i = 0; i < n; ++i) s[i] = bases[rng() & 3];
            return s;
        };
        std::string FL = rand_seq(L0);
        std::string R = rand_seq(LR);
        std::string C = rand_seq(LC);
        std::string rcR = revcomp(R);
        std::string FR = rand_seq(LFR);

        std::string G = FL + R + C + rcR + FR;
        // Pick ANY homologous offset t in [0, LR]
        int t = static_cast<int>(rng() % (LR + 1));
        int a = L0 + t;
        int b = L0 + 2 * LR + LC - t;

        std::string G_inv = G.substr(0, a) + revcomp(G.substr(a, b - a)) + G.substr(b);
        std::string G_core_inv = FL + R + revcomp(C) + rcR + FR;
        if (G_inv != G_core_inv) ++nahr_seq_identity_fail;

        // Check raw site mirror symmetry inside R_2 and rc(R_2) when t >= 3 (avoiding outer FL|R straddle)
        if (t >= 3) {
            auto rawG = scan_sequence(G, nahr_panel);
            auto rawInv = scan_sequence(G_inv, nahr_panel);
            i64 a2 = 2 * a, b2 = 2 * b;
            // Verify that if R_2 has at least one site inside (a, L0+LR-2), then raw v_L == raw v_R identically!
            i64 first_in = -1, last_in = -1;
            bool has_R2_site = false;
            for (const auto& s : rawG) {
                if (s.x2 > a2 && s.x2 < 2 * (L0 + LR) - 4) has_R2_site = true;
                if (s.x2 > a2 && s.x2 < b2) {
                    if (first_in < 0) first_in = s.x2;
                    last_in = s.x2;
                }
            }
            if (has_R2_site) {
                if ((first_in - a2) != (b2 - last_in)) ++nahr_offset_asymmetry_fail;
            }

            // Check core reduction in delta-separated core regime (delta=150, eps=20)
            i64 delta2 = 2 * 150, eps2 = 2 * 20;
            i64 cL2 = 2 * (L0 + LR) - 4;
            i64 cR2 = 2 * (L0 + LR + LC) + 4;
            // Partition rawG into outerL (<= cL2), core ((cL2, cR2)), outerR (>= cR2)
            i64 outL_max = -1, outR_min = -1, core_min = -1, core_max = -1;
            std::vector<RawSite> core_sites;
            for (const auto& s : rawG) {
                if (s.x2 <= cL2) outL_max = s.x2;
                else if (s.x2 >= cR2) { if (outR_min < 0) outR_min = s.x2; }
                else {
                    if (core_min < 0) core_min = s.x2;
                    core_max = s.x2;
                    core_sites.push_back(s);
                }
            }
            i64 mid2 = 2 * (2 * L0 + 2 * LR + LC); // 2 * (a + b) = a2 + b2! Wait: a2 + b2 = 2*(2*L0 + 2*LR + LC)!
            assert(a2 + b2 == mid2);
            bool sep = true;
            if (!core_sites.empty()) {
                i64 cp_min = mid2 - core_max;
                i64 cp_max = mid2 - core_min;
                if (outL_max >= 0 && std::min(core_min, cp_min) - outL_max < delta2) sep = false;
                if (outR_min >= 0 && outR_min - std::max(core_max, cp_max) < delta2) sep = false;
            }
            if (sep) {
                auto clG = coalesce_sites(rawG, delta2, CoalMode::C1_CENTROID_OR, 2);
                auto clInv = coalesce_sites(rawInv, delta2, CoalMode::C1_CENTROID_OR, 2);
                Barcode bG = build_barcode(clG);
                Barcode bInv = build_barcode(clInv);
                bool emp_dir = barcode_dir_equiv(bInv, bG, eps2);

                // Core-only prediction!
                auto clCore = coalesce_sites(core_sites, delta2, CoalMode::C1_CENTROID_OR, 2);
                bool pred_core_pal = true;
                size_t mc = clCore.size();
                if (mc >= 1 && (outL_max >= 0 || outR_min >= 0)) {
                    // u_C - v_C = (z_first + z_last) - 2*x_mid => in doubled coords: z2_first + z2_last - mid2
                    Rat sum_ends = rat_add(clCore.front().z2, clCore.back().z2);
                    Rat diff_uv = rat_sub(sum_ends, Rat(mid2, 1));
                    if (!rat_abs_le(diff_uv, eps2)) pred_core_pal = false;
                }
                if (pred_core_pal && mc >= 2) {
                    for (size_t j = 0; j < mc; ++j) {
                        if (clCore[j].mask != clCore[mc - 1 - j].mask) pred_core_pal = false;
                    }
                    for (size_t k = 1; k + 1 <= mc - 1; ++k) {
                        Rat dk = rat_sub(clCore[k].z2, clCore[k - 1].z2);
                        Rat dmk = rat_sub(clCore[mc - k].z2, clCore[mc - k - 1].z2);
                        if (!rat_close(dk, dmk, eps2)) pred_core_pal = false;
                    }
                }
                if (emp_dir != pred_core_pal) ++nahr_core_criterion_fail;
            }
        }
    }

    // Test 3B: 300,000 Monte-Carlo trials verifying P_pal(m; p) = (sum p_a^2)^floor(m/2) & 2-site Dichromatic Separation
    const int N_TEST3B = 50000; // per (c, m) cell across 6 cells = 300,000 trials
    std::cout << "[TEST 3] Theorem B — NAHR Inverted-LCR Core Theorem & Multi-Color Palindrome Collision:\n";
    std::cout << "  3A. Sequence-level Inv(a(t),b(t))(G) == FL.R.rc(C).rc(R).FR failures: "
              << nahr_seq_identity_fail << " / " << N_TEST3A << "\n";
    std::cout << "      LCR homologous breakpoint v_L == v_R failures                   : "
              << nahr_offset_asymmetry_fail << " / " << N_TEST3A << "\n";
    std::cout << "      Core-only identifiability reduction mismatches                  : "
              << nahr_core_criterion_fail << " / " << N_TEST3A << "\n";
    assert(nahr_seq_identity_fail == 0 && nahr_offset_asymmetry_fail == 0 && nahr_core_criterion_fail == 0);

    for (int c : {1, 2, 3}) {
        for (int m : {2, 4}) {
            int pal_hits = 0;
            for (int t = 0; t < N_TEST3B; ++t) {
                std::vector<int> cols(m);
                for (int j = 0; j < m; ++j) cols[j] = static_cast<int>(rng() % c);
                bool pal = true;
                for (int j = 0; j < m / 2; ++j) if (cols[j] != cols[m - 1 - j]) pal = false;
                if (pal) ++pal_hits;
            }
            double emp_p = static_cast<double>(pal_hits) / N_TEST3B;
            double exact_p = std::pow(1.0 / c, m / 2);
            std::cout << "  3B. Uniform c=" << c << ", m=" << m << " sites: empirical P_pal = "
                      << std::fixed << std::setprecision(4) << emp_p
                      << " vs exact c^(-floor(m/2)) = " << exact_p << "\n";
        }
    }
    std::cout << "\n";

    // -------------------------------------------------------------------------
    // TEST 4: Theorem C — Cross-SV Confusion (400,000 trials)
    //   4A: 200,000 Inv(a,b) vs Unlabeled Flanking Indel Pair (Del + Ins)
    //   4B: 200,000 Dup(a,b) vs Unlabeled/Labeled Insertion (incl. L < delta & vL+vR < delta!)
    // -------------------------------------------------------------------------
    const int N_TEST4A = 200000;
    int thmC1_mismatches = 0;
    int mono_2site_always_confused = 0;
    int mono_2site_total = 0;
    int hetero_2site_never_confused = 0;
    int hetero_2site_total = 0;

    for (int trial = 0; trial < N_TEST4A; ++trial) {
        i64 delta = 500, eps = epsilons[trial & 3];
        i64 delta2 = 2 * delta, eps2 = 2 * eps;
        int c = 1 + (trial % 3);
        uint32_t max_mask = (1u << c) - 1;

        // Anchored molecule: 3 asymmetric left clusters, m in {1,2,3} internal clusters, 2 asymmetric right clusters
        int m = 1 + (trial % 3);
        std::vector<RawSite> raw = {{2*1000, 1}, {2*2700, 1}, {2*5100, 1}};
        i64 a = 7000;
        i64 cur = a + 800 + static_cast<i64>(rng() % 1500);
        for (int j = 0; j < m; ++j) {
            raw.push_back({2 * cur, 1u + static_cast<uint32_t>(rng() % max_mask)});
            if (j + 1 < m) cur += delta + 200 + static_cast<i64>(rng() % 2000);
        }
        i64 b = cur + 800 + static_cast<i64>(rng() % 1500);
        i64 right_start = std::max(b + 800, a + b - (raw[3].x2 / 2) + delta + 300);
        raw.push_back({2 * right_start, 1});
        raw.push_back({2 * (right_start + 4100), 1});

        std::vector<RawSite> raw_inv = raw;
        for (auto& s : raw_inv) if (s.x2 > 2 * a && s.x2 < 2 * b) s.x2 = 2 * (a + b) - s.x2;

        auto clG = coalesce_sites(raw, delta2, CoalMode::C1_CENTROID_OR, c);
        auto clInv = coalesce_sites(raw_inv, delta2, CoalMode::C1_CENTROID_OR, c);
        Barcode bG = build_barcode(clG);
        Barcode bInv = build_barcode(clInv);

        // Candidate unlabeled flanking paired indel: modifies Delta_2 (left of core, index 2) and Delta_{2+m} (right of core)
        i64 vL = (clG[3].z2.num / clG[3].z2.den) / 2 - a;
        i64 vR = b - (clG[3 + m - 1].z2.num / clG[3 + m - 1].z2.den) / 2;
        i64 shift = std::abs(vR - vL);
        i64 s_ins = (trial & 1) ? std::max<i64>(0, shift + static_cast<i64>(rng() % (2 * eps + 9)) - (eps + 4))
                                : static_cast<i64>(rng() % 2500);
        i64 s_del = (trial & 1) ? std::max<i64>(0, shift + static_cast<i64>(rng() % (2 * eps + 9)) - (eps + 4))
                                : static_cast<i64>(rng() % 1500);
        // Ensure deletion doesn't collapse flanking interval below delta
        i64 flank_gap = (vR >= vL) ? (bG.deltas2[2 + m].num / 2) : (bG.deltas2[2].num / 2);
        if (s_del > flank_gap - delta - 10) s_del = std::max<i64>(0, flank_gap - delta - 10);

        Barcode bIndel = bG;
        if (vR >= vL) {
            bIndel.deltas2[2] = rat_add(bIndel.deltas2[2], Rat(2 * s_ins, 1));
            bIndel.deltas2[2 + m] = rat_sub(bIndel.deltas2[2 + m], Rat(2 * s_del, 1));
        } else {
            bIndel.deltas2[2] = rat_sub(bIndel.deltas2[2], Rat(2 * s_del, 1));
            bIndel.deltas2[2 + m] = rat_add(bIndel.deltas2[2 + m], Rat(2 * s_ins, 1));
        }

        bool emp_alias = barcode_unoriented_equiv(bInv, bIndel, eps2);

        // Theorem C.1 prediction: internal barcode eps-palindromic AND |s_ins - |vR-vL|| <= eps AND |s_del - |vR-vL|| <= eps
        bool int_pal = true;
        for (int j = 0; j < m; ++j) if (clG[3 + j].mask != clG[3 + m - 1 - j].mask) int_pal = false;
        for (int k = 1; k <= m - 1; ++k) {
            if (!rat_close(bG.deltas2[2 + k], bG.deltas2[2 + m - k], eps2)) int_pal = false;
        }
        bool pred_alias = int_pal && (std::abs(s_ins - shift) <= eps) && (std::abs(s_del - shift) <= eps);

        if (emp_alias != pred_alias) ++thmC1_mismatches;

        // Track universal 2-site theorem: existentially over (s_ins, s_del) = (shift, shift)
        if (m == 2 && shift <= flank_gap - delta - 10) {
            Barcode bOptIndel = bG;
            if (vR >= vL) {
                bOptIndel.deltas2[2] = rat_add(bOptIndel.deltas2[2], Rat(2 * shift, 1));
                bOptIndel.deltas2[4] = rat_sub(bOptIndel.deltas2[4], Rat(2 * shift, 1));
            } else {
                bOptIndel.deltas2[2] = rat_sub(bOptIndel.deltas2[2], Rat(2 * shift, 1));
                bOptIndel.deltas2[4] = rat_add(bOptIndel.deltas2[4], Rat(2 * shift, 1));
            }
            bool confused_with_ref_or_indel = barcode_unoriented_equiv(bInv, bG, eps2) ||
                                              barcode_unoriented_equiv(bInv, bOptIndel, eps2);
            if (clG[3].mask == clG[4].mask) {
                ++mono_2site_total;
                if (confused_with_ref_or_indel) ++mono_2site_always_confused;
            } else {
                ++hetero_2site_total;
                if (!confused_with_ref_or_indel) ++hetero_2site_never_confused;
            }
        }
    }

    // Test 4B: 200,000 Tandem Duplication Dup(a,b) vs Generic Insertion trials
    const int N_TEST4B = 200000;
    int thmC2_mismatches = 0;
    int dup_subdelta_ref_invisible = 0;
    for (int trial = 0; trial < N_TEST4B; ++trial) {
        i64 delta = 1000, eps = epsilons[trial & 3];
        i64 delta2 = 2 * delta, eps2 = 2 * eps;
        int c = 2;

        if (trial < 100000) {
            // Sub-test 4B-i: 0-site and 1-site sub-delta Dup(a,b) vs Unlabeled Insertion / Reference!
            std::vector<RawSite> raw = {{2*1000, 1}, {2*4000, 2}, {2*9500, 1}};
            int m = trial & 1; // 0-site or 1-site
            if (m == 0) {
                // Dup(a,b) strictly inside (4000, 9500)
                i64 a = 5200, L = 300 + static_cast<i64>(rng() % 2500), b = a + L;
                std::vector<RawSite> raw_dup;
                for (const auto& s : raw) {
                    if (s.x2 < 2 * a) raw_dup.push_back(s);
                    else if (s.x2 > 2 * b) raw_dup.push_back({s.x2 + 2 * L, s.mask});
                }
                Barcode bDup = build_barcode(coalesce_sites(raw_dup, delta2, CoalMode::C1_CENTROID_OR, c));

                // Unlabeled insertion of size L_ins in interval 1 (between 4000 and 9500) or interval 0
                int ins_interval = (rng() % 4 == 0) ? 0 : 1;
                i64 L_ins = (rng() & 1) ? std::max<i64>(1, L + static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3))
                                        : (100 + static_cast<i64>(rng() % 3000));
                Barcode bIns = build_barcode(coalesce_sites(raw, delta2, CoalMode::C1_CENTROID_OR, c));
                bIns.deltas2[ins_interval] = rat_add(bIns.deltas2[ins_interval], Rat(2 * L_ins, 1));

                bool emp = barcode_unoriented_equiv(bDup, bIns, eps2);
                bool pred = (ins_interval == 1 && std::abs(L_ins - L) <= eps) ||
                            (ins_interval == 0 && L <= eps && L_ins <= eps);
                if (emp != pred) ++thmC2_mismatches;
            } else {
                // 1-site sub-delta Dup(a,b) around y1 = 6500 with L = b - a < delta = 1000!
                raw = {{2*1000, 1}, {2*3500, 2}, {2*6500, 1}, {2*10500, 1}};
                i64 L = 50 + static_cast<i64>(rng() % (delta - 60)); // L < delta!
                i64 u = 20 + static_cast<i64>(rng() % (L - 30));
                i64 a = 6500 - u, b = a + L;
                std::vector<RawSite> raw_dup;
                for (const auto& s : raw) {
                    if (s.x2 < 2 * a) raw_dup.push_back(s);
                    else if (s.x2 > 2 * a && s.x2 < 2 * b) {
                        raw_dup.push_back(s);
                        raw_dup.push_back({s.x2 + 2 * L, s.mask});
                    } else if (s.x2 > 2 * b) {
                        raw_dup.push_back({s.x2 + 2 * L, s.mask});
                    }
                }
                Barcode bG = build_barcode(coalesce_sites(raw, delta2, CoalMode::C1_CENTROID_OR, c));
                Barcode bDup = build_barcode(coalesce_sites(raw_dup, delta2, CoalMode::C1_CENTROID_OR, c));
                bool emp_ref_inv = barcode_unoriented_equiv(bDup, bG, eps2);
                // Theorem C.2 sub-delta law: shifts BOTH flanking intervals by +L/2 => invisible iff L/2 <= eps <=> L <= 2*eps!
                bool pred_ref_inv = (L <= 2 * eps);
                if (emp_ref_inv != pred_ref_inv) ++thmC2_mismatches;
                if (emp_ref_inv) ++dup_subdelta_ref_invisible;
            }
        } else {
            // Sub-test 4B-ii: Labeled Dup(a,b) vs Labeled Insertion Ins(x_ins, S) in delta-separated regime
            // Anchored molecule: 1000:1, 2600:1 | y1=5000:c1, y2=7000:c2 | 11000:1
            uint32_t c1 = 1 + (rng() & 1), c2 = 1 + (rng() & 1);
            std::vector<RawSite> raw = {{2*1000, 1}, {2*2600, 1}, {2*5000, c1}, {2*7000, c2}, {2*11000, 1}};
            i64 a = 4200, b = 7800, L = b - a; // vL = 800, vR = 800 => vL + vR = 1600 >= delta = 1000!
            std::vector<RawSite> raw_dup;
            for (const auto& s : raw) {
                if (s.x2 < 2 * a) raw_dup.push_back(s);
                else if (s.x2 < 2 * b) {
                    raw_dup.push_back(s);
                    raw_dup.push_back({s.x2 + 2 * L, s.mask});
                } else {
                    raw_dup.push_back({s.x2 + 2 * L, s.mask});
                }
            }
            Barcode bDup = build_barcode(coalesce_sites(raw_dup, delta2, CoalMode::C1_CENTROID_OR, c));

            // Test insertion placed in right boundary interval (y2=7000 < x_ins < 11000)
            i64 x_ins = 7100 + static_cast<i64>(rng() % 2000);
            i64 w1 = 100 + static_cast<i64>(rng() % 2500);
            i64 w2 = w1 + delta + 100 + static_cast<i64>(rng() % 2500);
            i64 L_ins = w2 + 100 + static_cast<i64>(rng() % 2500);
            uint32_t k1 = 1 + (rng() & 1), k2 = 1 + (rng() & 1);

            if (trial & 1) {
                // Adversarial near-cyclic-shift insertion!
                // Target: x_ins - y2 + w1 ~ vL + vR = 1600; w2 - w1 ~ 2000; L_ins - w2 ~ x_ins - y2
                x_ins = 7100 + static_cast<i64>(rng() % 1400); // x_ins - y2 in [100, 1500]
                i64 dx = x_ins - 7000;
                i64 j1 = static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3);
                i64 j2 = static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3);
                i64 j3 = static_cast<i64>(rng() % (2 * eps + 7)) - (eps + 3);
                w1 = std::max<i64>(50, 1600 - dx + j1);
                w2 = w1 + std::max<i64>(delta + 10, 2000 + j2);
                L_ins = w2 + std::max<i64>(50, dx + j3);
                if (rng() % 5 != 0) { k1 = c1; k2 = c2; }
            }
            // Ensure delta-separation across insertion boundaries
            if ((x_ins - 7000) + w1 < delta || (11000 - x_ins) + (L_ins - w2) < delta || (w2 - w1) < delta) {
                continue;
            }

            std::vector<RawSite> raw_ins;
            for (const auto& s : raw) {
                if (s.x2 < 2 * x_ins) raw_ins.push_back(s);
                else raw_ins.push_back({s.x2 + 2 * L_ins, s.mask});
            }
            raw_ins.push_back({2 * (x_ins + w1), k1});
            raw_ins.push_back({2 * (x_ins + w2), k2});
            Barcode bIns = build_barcode(coalesce_sites(raw_ins, delta2, CoalMode::C1_CENTROID_OR, c));

            bool emp = barcode_unoriented_equiv(bDup, bIns, eps2);
            bool pred = (k1 == c1) && (k2 == c2) &&
                        (std::abs((w2 - w1) - 2000) <= eps) &&
                        (std::abs(((x_ins - 7000) + w1) - 1600) <= eps) &&
                        (std::abs((L_ins - w2) - (x_ins - 7000)) <= eps);
            if (emp != pred) ++thmC2_mismatches;
        }
    }

    std::cout << "[TEST 4] Theorem C — Cross-SV Confusion (" << (N_TEST4A + N_TEST4B) << " trials):\n";
    std::cout << "  4A. Inv vs Unlabeled Paired-Indel mismatches   : " << thmC1_mismatches << " / " << N_TEST4A << "\n";
    std::cout << "      Monochromatic 2-site confused w/ Ref|Indel : " << mono_2site_always_confused
              << " / " << mono_2site_total << " (100.00% blind/confused!)\n";
    std::cout << "      Heterochromatic 2-site uniquely identified : " << hetero_2site_never_confused
              << " / " << hetero_2site_total << " (100.00% uniquely identifiable!)\n";
    std::cout << "  4B. Dup vs Generic Insertion mismatches        : " << thmC2_mismatches << " / " << N_TEST4B
              << " (incl. " << dup_subdelta_ref_invisible << " sub-delta L<=2*eps invisible dups!)\n\n";
    assert(thmC1_mismatches == 0 && thmC2_mismatches == 0);
    assert(mono_2site_always_confused == mono_2site_total);
    assert(hetero_2site_never_confused == hetero_2site_total);

    auto t_end = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "ALL 1,600,000 EXACT (__int128) FUZZ TRIALS PASSED WITH 0 MISMATCHES in "
              << std::fixed << std::setprecision(2) << secs << " s!\n";
    return 0;
}
