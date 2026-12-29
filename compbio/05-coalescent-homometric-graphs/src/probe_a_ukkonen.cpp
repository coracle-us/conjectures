// Probe A: Exact Unoriented Colored Interval Ukkonen Theorem Verification
// Pure C++20, public discrete mathematics / de Bruijn graph model only.

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <tuple>
#include <vector>

struct IntervalMap {
    // Linear colored interval map:
    // colors.size() == m, gaps.size() == m - 1 (positive integer gaps)
    std::vector<int> colors;
    std::vector<int64_t> gaps;

    int num_sites() const { return static_cast<int>(colors.size()); }

    IntervalMap reversed() const {
        IntervalMap r;
        r.colors.assign(colors.rbegin(), colors.rend());
        r.gaps.assign(gaps.rbegin(), gaps.rend());
        return r;
    }

    IntervalMap canonical() const {
        IntervalMap r = reversed();
        if (r.colors < colors || (r.colors == colors && r.gaps < gaps)) {
            return r;
        }
        return *this;
    }

    bool operator==(const IntervalMap& o) const {
        return colors == o.colors && gaps == o.gaps;
    }
    bool operator<(const IntervalMap& o) const {
        if (colors != o.colors) return colors < o.colors;
        return gaps < o.gaps;
    }
};

struct SubBarcode {
    std::vector<int> colors;
    std::vector<int64_t> gaps;

    SubBarcode canonical() const {
        SubBarcode r;
        r.colors.assign(colors.rbegin(), colors.rend());
        r.gaps.assign(gaps.rbegin(), gaps.rend());
        if (r.colors < colors || (r.colors == colors && r.gaps < gaps)) {
            return r;
        }
        return *this;
    }

    bool operator<(const SubBarcode& o) const {
        if (colors.size() != o.colors.size()) return colors.size() < o.colors.size();
        if (colors != o.colors) return colors < o.colors;
        return gaps < o.gaps;
    }
    bool operator==(const SubBarcode& o) const {
        return colors == o.colors && gaps == o.gaps;
    }
};

// Compute exact multiset of unoriented site-clipped sub-barcodes of physical span <= W
std::map<SubBarcode, int> compute_spectrum(const IntervalMap& M, int64_t W) {
    std::map<SubBarcode, int> spec;
    int m = M.num_sites();
    for (int a = 0; a < m; ++a) {
        int64_t span = 0;
        SubBarcode sb;
        sb.colors.push_back(M.colors[a]);
        spec[sb.canonical()]++;
        for (int b = a + 1; b < m; ++b) {
            span += M.gaps[b - 1];
            if (span > W) break;
            sb.gaps.push_back(M.gaps[b - 1]);
            sb.colors.push_back(M.colors[b]);
            spec[sb.canonical()]++;
        }
    }
    return spec;
}

// Check if M has >= 2 distinct reconstructions (up to global reversal) with exact same spectrum at W.
// Uses exact backtracking with incremental sub-barcode pruning!
struct ExactReconstructor {
    int m;
    int64_t W;
    std::map<SubBarcode, int> target_spec;
    std::map<int, int> avail_colors;
    std::map<int64_t, int> avail_gaps;
    IntervalMap cur;
    std::set<IntervalMap> solutions;
    int max_solutions = 2;

    bool dfs(int pos) {
        if (static_cast<int>(solutions.size()) >= max_solutions) return true;
        if (pos == m) {
            // Every sub-barcode of cur with span <= W was decremented from target_spec without going negative;
            // verify all counts in target_spec reached 0!
            bool all_zero = true;
            for (const auto& [k, cnt] : target_spec) {
                if (cnt != 0) { all_zero = false; break; }
            }
            if (all_zero) {
                solutions.insert(cur.canonical());
            }
            return static_cast<int>(solutions.size()) >= max_solutions;
        }

        // Choose gap[pos-1] and colors[pos]
        for (auto& [g, g_cnt] : avail_gaps) {
            if (g_cnt == 0) continue;
            g_cnt--;
            cur.gaps.push_back(g);

            for (auto& [c, c_cnt] : avail_colors) {
                if (c_cnt == 0) continue;
                c_cnt--;
                cur.colors.push_back(c);

                // Collect all newly formed sub-barcodes ending at pos with span <= W
                std::vector<SubBarcode> added;
                added.reserve(pos + 1);
                bool ok = true;

                // Single site at pos
                {
                    SubBarcode sb;
                    sb.colors.push_back(c);
                    SubBarcode can = sb.canonical();
                    auto it = target_spec.find(can);
                    if (it == target_spec.end() || it->second == 0) {
                        ok = false;
                    } else {
                        it->second--;
                        added.push_back(can);
                    }
                }

                int64_t span = 0;
                for (int a = pos - 1; ok && a >= 0; --a) {
                    span += cur.gaps[a];
                    if (span > W) break;
                    SubBarcode sb;
                    sb.colors.assign(cur.colors.begin() + a, cur.colors.begin() + pos + 1);
                    sb.gaps.assign(cur.gaps.begin() + a, cur.gaps.begin() + pos);
                    SubBarcode can = sb.canonical();
                    auto it = target_spec.find(can);
                    if (it == target_spec.end() || it->second == 0) {
                        ok = false;
                    } else {
                        it->second--;
                        added.push_back(can);
                    }
                }

                if (ok) {
                    dfs(pos + 1);
                }

                // Rollback spectrum decrements
                for (const auto& can : added) {
                    target_spec[can]++;
                }
                cur.colors.pop_back();
                c_cnt++;
                if (static_cast<int>(solutions.size()) >= max_solutions) break;
            }

            cur.gaps.pop_back();
            g_cnt++;
            if (static_cast<int>(solutions.size()) >= max_solutions) break;
        }
        return static_cast<int>(solutions.size()) >= max_solutions;
    }

    bool is_unique(const IntervalMap& M, int64_t test_W) {
        m = M.num_sites();
        W = test_W;
        int64_t max_gap = 0;
        for (int64_t g : M.gaps) max_gap = std::max(max_gap, g);
        if (W < max_gap) return false; // Unobserved gap can be varied arbitrarily

        target_spec = compute_spectrum(M, W);
        avail_colors.clear();
        for (int c : M.colors) avail_colors[c]++;
        avail_gaps.clear();
        for (int64_t g : M.gaps) avail_gaps[g]++;

        solutions.clear();
        cur.colors.clear();
        cur.gaps.clear();

        for (auto& [c, c_cnt] : avail_colors) {
            if (c_cnt == 0) continue;
            c_cnt--;
            cur.colors.push_back(c);
            SubBarcode sb;
            sb.colors.push_back(c);
            SubBarcode can = sb.canonical();
            target_spec[can]--;

            dfs(1);

            target_spec[can]++;
            cur.colors.pop_back();
            c_cnt++;
            if (static_cast<int>(solutions.size()) >= max_solutions) break;
        }
        return solutions.size() == 1;
    }
};

// Exact ground-truth W*(M): minimum integer W >= max_gap for which M is uniquely reconstructible
int64_t exact_W_star(const IntervalMap& M, IntervalMap* witness_alt = nullptr) {
    int64_t max_gap = 0;
    int64_t total_len = 0;
    for (int64_t g : M.gaps) {
        max_gap = std::max(max_gap, g);
        total_len += g;
    }
    if (M.num_sites() <= 1) return 0;

    // Binary search over ALL integers W in [max_gap, total_len + 1]
    // (Critical: W*(M) need not be a sub-barcode span of M itself — negative evidence of an absent span-W sub-barcode in M' resolves M!)
    ExactReconstructor rec;
    int64_t lo = max_gap, hi = total_len + 1;
    while (lo < hi) {
        int64_t mid = lo + (hi - lo) / 2;
        if (rec.is_unique(M, mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    int64_t w_star = lo;
    if (witness_alt != nullptr && w_star > max_gap) {
        rec.is_unique(M, w_star - 1);
        IntervalMap canM = M.canonical();
        for (const auto& s : rec.solutions) {
            if (!(s == canM)) {
                *witness_alt = s;
                break;
            }
        }
    }
    return w_star;
}

// Discretize M into an explicit integer string S over alphabet:
// 0 = 1 unit of backbone gap, c > 0 = site with color c!
// Wait: a gap of length g has (g - 1) zeros? NO! Be very careful with physical length!
// If sites are at integer coordinates x_0 = 0, x_1, ..., x_{m-1} = L:
// Represent each half-unit or represent interval [0, L] as alternating:
// site at x_i (point), unit open intervals (k, k+1) for k = 0..L-1!
// Total tokens in string representation of [0, L]:
// Token 2*k (k = 0..L) is site color at coordinate k (0 if no site at k, color c > 0 if site at k)!
// Token 2*k + 1 (k = 0..L-1) is always -1 (representing the unit open segment (k, k+1) of physical length 1)!
// Let's check physical span of ANY substring S[i..j] of this 2L+1 token array!
// Count of (-1) tokens inside S[i..j] is LITERALLY the exact physical length!
// Wait: an open segment of physical length W on R corresponds to a substring S[i..j] that:
// starts and ends with (-1) tokens and contains W tokens of (-1) (so 2*W - 1 tokens total? Wait:
// two unit segments (-1), (0), (-1) has length 2 and 3 tokens: (-1, site_or_0, -1)!
// In general, a continuous open segment (k, k + W) for integers k, W >= 1 is LITERALLY
// S[2*k + 1 .. 2*(k+W) - 1], which has length 2*W - 1 tokens and starts/ends on (-1) tokens!!
// Check: for k=0, W=1: S[1..1] = (-1) (open interval (0, 1), contains NO sites!).
// For k=0, W=2: S[1..3] = (-1, token_at_1, -1) (open interval (0, 2), contains site at 1 if any!).
// AND on the infinite-exterior circle (prepend & append INF = L + 5 unit segments of (-1, 0)):
// Let's check what classical double-stranded Ukkonen condition on this token string gives!

std::vector<int> build_padded_token_string(const IntervalMap& M, int64_t pad) {
    // Pad with `pad` empty unit intervals before x_0 and after x_{m-1}
    // Wait: on the circle with exterior gap = 2*pad + 1, let's build linear padded string with `pad` units at both ends,
    // OR circular token array with exterior gap `ext_gap`!
    std::vector<int> tok;
    // Start at coordinate -pad .. L + pad:
    // Actually circular array of circumference C = L + ext_gap:
    // Place x_0 at 0, x_1 at g_0, ..., x_{m-1} at L, and empty backbone from L to C = L + ext_gap!
    int64_t L = 0;
    for (int64_t g : M.gaps) L += g;
    int64_t C = L + pad;
    tok.assign(2 * C, 0);
    for (int64_t k = 0; k < C; ++k) {
        tok[2 * k + 1] = -1; // open unit interval (k, k+1)
    }
    int64_t x = 0;
    tok[0] = M.colors[0];
    for (size_t i = 0; i < M.gaps.size(); ++i) {
        x += M.gaps[i];
        tok[2 * x] = M.colors[i + 1];
    }
    return tok;
}

// Compute theoretical W*_pred(M) using candidate Repeat Obstruction Theorem on M_circ!
// Let's test exact polynomial-time formula directly on (colors, gaps) WITHOUT even expanding by L!
// Wait: FIRST let's test the token-circle double-stranded Ukkonen formula AND direct algebraic interval formula!
int64_t predicted_W_star_formula(const IntervalMap& M) {
    int m = M.num_sites();
    if (m <= 1) return 0;
    int64_t max_gap = 0;
    int64_t total_len = 0;
    for (int64_t g : M.gaps) {
        max_gap = std::max(max_gap, g);
        total_len += g;
    }
    const int64_t INF = total_len + max_gap + 10;

    // Circular sequence of m sites and m gaps, where gap[m-1] = INF (the exterior gap)
    std::vector<int> C = M.colors;
    std::vector<int64_t> G = M.gaps;
    G.push_back(INF);

    auto mod = [m](int x) { return (x % m + m) % m; };

    int64_t best = max_gap;

    // 1. Direct repeats on the m-cycle:
    // Two distinct start sites i != j matching for r >= 1 sites:
    // C[i+t] == C[j+t] for t = 0..r-1, and G[i+t] == G[j+t] for t = 0..r-2 (excluding exterior INF matching itself since INF occurs only once).
    // Wait: when do two direct repeats create non-uniqueness on a circle?
    // On a single-stranded circle:
    // - An INTERLEAVED pair of direct repeats (R1, R2) and (S1, S2) appearing in cyclic order R1 .. S1 .. R2 .. S2!
    //   Then min(|R|, |S|) is an obstruction!
    // -Wait: what if R itself appears >= 3 times (triple direct repeat R1 .. R2 .. R3)?
    //   Note a triple repeat R1 .. R2 .. R3 IS an interleaved pair with S = R (choose R1, R3 and S1 = R2, S2 = R3? Wait: in cyclic order R1, R2, R3, switching at R1->R2->R3->R1 swaps the two arcs between R1..R2 and R2..R3 PROVIDED those two arcs are unequal!).
    // 2. Inverted repeats on the m-cycle:
    // Suppose site block i .. i+r-1 (forward) matches j .. j-(r-1) (backward):
    // C[i+t] == C[j-t] for t = 0..r-1, and G[i+t] == G[j-1-t] for t = 0..r-2.
    //Wait: can r = 0 (purely inside two empty gaps, 0 sites)?
    // For r = 0, any two distinct gaps G[i] and G[j] share an empty repeat of length min(G[i], G[j]),
    // which is ALWAYS <= second_largest_gap(G)! Since G contains INF and max_gap, min(INF, max_gap) = max_gap, already in `best = max_gap`!
    // What about r >= 1 for inverted repeat i (forward, r sites) and j (backward, r sites)?
    // Left flank of R1 is G[i-1], right flank of R1 is G[i+r-1].
    // In backward R2 (sites j, j-1, ..., j-r+1):
    // "start" flank (before site j going backward) is G[j], "end" flank (after site j-r+1 going backward) is G[j-r].
    // WAIT: what if R1 and R2 overlap or share a boundary interval?!
    // Let's check EXACTLY when flipping the core between R1 and R2 produces a DIFFERENT canonical IntervalMap!

    // Let's first collect all maximal direct repeat occurrences and all inverted repeat pairs,
    // AND let's test the exact flip / 2-switch condition!

    // Let's check inverted repeats (r >= 1):
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            for (int r = 1; r <= m; ++r) {
                // Check if forward block of r sites starting at i matches backward block of r sites starting at j
                if (C[mod(i + r - 1)] != C[mod(j - (r - 1))]) break;
                if (r >= 2 && G[mod(i + r - 2)] != G[mod(j - (r - 1))]) break;

                // Ensure the two site sets {i..i+r-1} and {j-(r-1)..j} are DISJOINT on the m-cycle!
                // Wait: CAN an inverted repeat with OVERLAPPING site sets allow a valid flip?!
                // Let's check! In a palindrome like A - B - A, R1 = A - B and R2 = rev(B - A) = A - B share site B!
                // There is NO core Y strictly between R1 and R2 if they share a site!
                // Because on the circle, an inverted flip reverses an arc Y bounded by R1 on one side and R2 on the other,
                // leaving R1, R2, and the complementary arc Z untouched — which REQUIRES R1 and R2 to be disjoint arcs on the circle!
                if (2 * r > m) continue;
                // Check disjointness of site indices:
                // Forward block occupies r consecutive sites: i, i+1, ..., i+r-1.
                // Backward block occupies r consecutive sites: j-r+1, ..., j.
                int start2 = mod(j - r + 1);
                int dist = mod(start2 - i); // circular distance from i forward to start2
                if (dist < r || dist > m - r) continue; // site blocks overlap!

                // Now site blocks are disjoint!
                // Arc 1 between end of R1 (site i+r-1) and start of R2 going forward (site j-r+1):
                // How many gap intervals lie between site (i+r-1) and site (j-r+1)?
                // It is `dist - r + 1` gap intervals!
                // Specifically:
                // If dist == r, site (i+r-1) and site (j-r+1) are ADJACENT across the SINGLE gap G[i+r-1]!
                // In that case, G[i+r-1] IS the entire arc between them — which is symmetric (just a continuous empty gap!), so flipping inside a single gap does nothing!
                // Wait: what about the OTHER arc (between site j and site i going forward)?
                // Its number of gap intervals is (m - dist - r + 1).
                int gaps_arc1 = dist - r + 1;       // from site i+r-1 to site j-r+1
                int gaps_arc2 = m - dist - r + 1;   // from site j to site i

                // Flanking extensions into the boundary gaps!
                // At the (i+r-1) / (j-r+1) side:
                // R1's right gap is G[i+r-1]; R2's corresponding right gap (after j-r+1 going backward) is G[j-r]!
                // Wait: if gaps_arc1 == 1, then mod(i+r-1) == mod(j-r) — THEY ARE THE SAME GAP!
                // If they are the SAME gap g, you can split g = g/2 + g/2 (at most g/2 for each copy so the two extended open arcs stay disjoint!), AND the core between them has length 0 (symmetric), so you CANNOT flip arc 1 — you could only flip arc 2!
                // Let's compute the exact max disjoint extension ext_right (into arc 1) and ext_left (into arc 2):
                int64_t g_r1_right = G[mod(i + r - 1)];
                int64_t g_r2_right = G[mod(j - r)];
                int64_t g_r1_left  = G[mod(i - 1)];
                int64_t g_r2_left  = G[mod(j)];

                int64_t span_sites = 0;
                for (int t = 0; t < r - 1; ++t) span_sites += G[mod(i + t)];

                // Case 1: Flip arc 1 (between site i+r-1 and site j-r+1, leaving INF in arc 2 untouched if INF is in arc 2!)
                // Wait: on the circle with a UNIQUE gap INF, flipping an arc NOT containing INF keeps INF intact and flips the core inside the linear map;
                // flipping the arc CONTAINING INF is equivalent (up to global reversal of the whole circle!) to flipping the arc NOT containing INF!!
                // CHECK THAT! On ANY circle C = R1 . Y1 . rev(R1) . Y2:
                // Reversing the entire circle maps R1 . rev(Y1) . rev(R1) . Y2  --->  rev(Y2) . R1 . Y1 . rev(R1) ==_rot R1 . Y1 . rev(R1) . rev(Y2)!!
                // SO FLIPPING Y1 AND FLIPPING Y2 PRODUCE THE **EXACT SAME** UNORIENTED CIRCULAR CHROMOSOME!!
                // Wait: AND it only gives a VALID linear map (with INF still appearing as a single exterior gap of length INF!)
                // if the arc containing INF is NOT altered (so we view it as flipping the arc NOT containing INF),
                // OR if INF is partially borrowed into R1 / rev(R1) while keeping INF's remaining core >= INF - borrowed... wait:
                // Look at M = (10, 3, 7, 11, INF) earlier!
                // Earlier, INF WAS inside Y2, and we borrowed `10` from INF into rev(R1), and flipped Y2 (which moved `1` across INF) —
                // WHICH WAS IDENTICAL TO FLIPPING Y1 (the arc NOT containing INF)!!
                // Let's check! In M = (10, 3, 7, 11, INF):
                // R1 = `0x7 [1] 0x10` (around site between 7 and 11), rev(R1) = `0x10 [1] 0x7` (around site between INF and 10).
                // What were the TWO arcs Y1 and Y2 between R1 and rev(R1)?
                // - One arc was `0x1 [1] (INF - 10)` (CONTAINS INF!). Flipping it left `INF` intact as `10 + (INF - 10) = INF`!!
                //   Why did INF stay intact?! Because rev(R1) borrowed `10` from ONE end of INF, and flipping `0x1 [1] (INF - 10)` to `(INF - 10) [1] 0x1` glued `(INF - 10)` right onto R1's `10` ( wait: onto R1's `10`!! So `10 + (INF - 10) = INF` STILL REMAINED A SINGLE GAP OF LENGTH INF!!)!
                // - What if we flipped the OTHER arc `0x3 [1] 3 [1]` (Wait: `0x3 [1] 3` between `10` and `7`, which was `0x3 [1] 0x3` — symmetric!!)?
                //   Aha!! Flipping Y1 (`0x3 [1] 0x3`) did NOTHING because Y1 was palindromic, WHEREAS flipping Y2 (`0x1 [1] (INF - 10)`) WAS ASYMMETRIC AND STILL KEPT A GAP OF LENGTH `INF`!!

                // WHOA!! Let's check BOTH possibilities (flip Y1 vs flip Y2) directly by constructing the resulting circular map and checking if:
                // (a) it still has a gap of length INF, and
                // (b) cutting at INF gives a canonical linear map != M.canonical()!

                // How can we split the boundary gaps maximally while keeping Y1 and Y2 non-negative?
                int64_t ext1 = (gaps_arc1 == 1) ? (g_r1_right / 2) : std::min(g_r1_right, g_r2_right);
                int64_t ext2 = (gaps_arc2 == 1) ? (g_r1_left  / 2) : std::min(g_r1_left,  g_r2_left);
                // Wait: if gaps_arc1 == 1 and g_r1_right is ODD, say g = 5, can we take ext1 = 2.5?!
                // If g = 5, gap_arc1 is a single gap of length 5 (symmetric!), so Y1 has length 5 - 2*ext1, which is pure empty backbone (always symmetric!),
                // and flipping Y2 across a single odd gap g = 5:
                // Check M = (5, 3, 10) -> wait: around a single odd gap g = 5 between R1 and rev(R1):
                // R1 . (0x5) . rev(R1) . Y2: reversing R1 . (0x5) . rev(R1) gives R1 . (0x5) . rev(R1) — you don't even split the 5, the ENTIRE `R1 . 0x5 . rev(R1)` is ALREADY A PALINDROME!!
                // WAIT A SECOND!!
                // READ THAT AGAIN!!
                // IF `gaps_arc1 == 1` (meaning R1 and rev(R1) meet at a single gap g_mid!), THEN `R1 . g_mid . rev(R1)` IS **A SINGLE PALINDROME OF LENGTH `2*span(R1) + g_mid + 2*ext2`**?!
                // NO! Wait: if you flip Y2, any window inside `R1 . g_mid . rev(R1)` maps to its reversal inside `R1 . g_mid . rev(R1)` REGARDLESS OF HOW LONG IT IS — EVEN IF IT SPANS ACROSS ALL OF `R1 . g_mid . rev(R1)`!!
                // WAIT A SECOND!! IS THAT TRUE?!
                // TEST THIS THOUGHT IMMEDIATELY!!
                // Suppose P = `R1 . g_mid . rev(R1)` is a HUGE PALINDROME, so M = `X . P . Z` (linear: `INF . X . P . Z`)!
                // Wait: if M = `X . P . Z` where P = rev(P), can you flip `X` and `Z`?!
                // `X . P . Z` reversed is `rev(Z) . rev(P) . rev(X) = rev(Z) . P . rev(X)`!
                // Wait: `X . P . Z` vs `X . P . rev(Z)`? NO! In `X . P . rev(Z)`, windows spanning from `P` into `rev(Z)` have length only `|P| + eps`, wait:
                // In `X . P . Z`, windows inside `P . Z` when reversed look like `rev(Z) . P`, NOT `P . rev(Z)` (unless `X` and `Z` share flanks, i.e., `P` appears TWICE, not once!!)!
                // Right! On a circle `P . Y2`, reversing `Y2` gives `P . rev(Y2) ==_rev Y2 . rev(P) = Y2 . P ==_rot P . Y2` — IT IS THE **SAME** CIRCULAR CHROMOSOME!!
                // PHEW!! When `gaps_arc1 == 1`, `Y1` is just a single empty gap (a palindrome!), so `R1 . Y1 . rev(R1)` is a palindrome `P`, and flipping `Y2` produces `P . rev(Y2)` which is GLOBALLY ISOMORPHIC (by reversal + rotation) to `P . Y2`!!
                // Let's double check that!
                // `rev(R1 . g_mid . rev(R1) . Y2) = rev(Y2) . R1 . g_mid . rev(R1) ==_rot R1 . g_mid . rev(R1) . rev(Y2)`!
                // YES!! Whenever EITHER `Y1` OR `Y2` is palindromic (`Y1 == rev(Y1)` OR `Y2 == rev(Y2)`), flipping `Y1` (or `Y2`) yields the EXACT SAME unoriented circular chromosome!!
                // BOTH `Y1 != rev(Y1)` AND `Y2 != rev(Y2)` ARE REQUIRED FOR AN INVERTED FLIP TO CHANGE THE UNORIENTED CIRCULAR CHROMOSOME!!

                if (gaps_arc1 == 1 || gaps_arc2 == 1) continue; // Then Y1 or Y2 is a single empty gap (hence palindromic!), so flip is globally isomorphic!

                // Now gaps_arc1 >= 2 and gaps_arc2 >= 2!
                // So ext1 = min(g_r1_right, g_r2_right) and ext2 = min(g_r1_left, g_r2_left) are completely independent!
                // Let's construct the flipped circular map (by reversing Y1, the core of arc 1 after trimming ext1 from both ends)
                // and check if it produces a valid linear map (has an INF gap) distinct from M.canonical()!
                // Wait: what if we reverse Y1 vs reverse Y2? As we just proved, reversing Y1 and reversing Y2 produce the EXACT SAME unoriented circular map!
                // Let's build the circular sequence after reversing Y1:
                // Y1 starts with remaining gap (g_r1_right - ext1), then internal sites C[i+r], G[i+r], ..., C[j-r], then remaining gap (g_r2_right - ext1).
                // Reversing Y1 replaces:
                // - G[i+r-1] (= ext1 + (g_r1_right - ext1)) with ext1 + (g_r2_right - ext1) = g_r2_right!
                // - G[j-r]   (= (g_r2_right - ext1) + ext1) with (g_r1_right - ext1) + ext1 = g_r1_right!
                // - And reverses the sequence of internal sites C[i+r .. j-r] and internal gaps G[i+r .. j-r-1]!
                // WAIT A SECOND! LOOK HOW SIMPLE THAT IS ON (C, G)!!
                // Reversing Y1 literally just reverses the subarray of sites C[i+r .. j-r] AND reverses the ENTIRE subarray of gaps G[i+r-1 .. j-r]!!
                // CHECK THAT ALGEBRA!!
                // Before flip: G[i+r-1] = g_r1_right, ..., G[j-r] = g_r2_right!
                // Since ext1 = min(g_r1_right, g_r2_right):
                // ext1 + (g_r2_right - ext1) = g_r2_right = G[j-r]!!
                // (g_r1_right - ext1) + ext1 = g_r1_right = G[i+r-1]!!
                // IT LITERALLY JUST REVERSES C[i+r .. j-r] AND G[i+r-1 .. j-r], PRESERVING ALL GAP MULTISETS (SO `INF` IS ALWAYS PRESERVED IF `INF` IS IN Y2, AND EVEN IF `INF` IS IN Y1 IT IS JUST MOVED TO ANOTHER POSITION ON THE CIRCLE AS `INF` — WAIT: IF `INF` WAS ONE OF G[i+r-1] OR G[j-r], SAY G[j-r] = INF, THEN ext1 = min(g_r1_right, INF) = g_r1_right, AND REVERSING G[i+r-1 .. j-r] STILL PRESERVES `INF` AS AN ELEMENT OF G!!)!!

                std::vector<int> C2 = C;
                std::vector<int64_t> G2 = G;
                int num_y1_sites = gaps_arc1 - 1; // >= 1
                for (int t = 0; t < num_y1_sites; ++t) {
                    C2[mod(i + r + t)] = C[mod(j - r - t)];
                }
                for (int t = 0; t < gaps_arc1; ++t) {
                    G2[mod(i + r - 1 + t)] = G[mod(j - r - t)];
                }

                // Cut (C2, G2) at the unique INF gap to extract the linear IntervalMap!
                int inf_idx = -1;
                for (int k = 0; k < m; ++k) {
                    if (G2[k] == INF) { inf_idx = k; break; }
                }
                assert(inf_idx != -1);
                IntervalMap M2;
                for (int t = 0; t < m; ++t) {
                    int idx = mod(inf_idx + 1 + t);
                    M2.colors.push_back(C2[idx]);
                    if (t < m - 1) M2.gaps.push_back(G2[idx]);
                }

                if (!(M2.canonical() == M.canonical())) {
                    int64_t len = ext1 + span_sites + ext2;
                    best = std::max(best, len);
                }
            }
        }
    }

    // 2. Direct interleaved repeats (and triple repeats) on the m-cycle!
    // Wait: what if we enumerate all forward repeat pairs R = (i1, i2, r) (with disjoint or non-identical starts i1 < i2)
    // and check interleaved pairs (i1 < k1 < i2 < k2 in cyclic order)?
    // Let's collect all valid forward repeat pairs (i1, i2, r, eff_len, left_cut_pos, right_cut_pos):
    struct ForwardRepeat {
        int i1, i2, r;
        int64_t eff_len;
    };
    std::vector<ForwardRepeat> freps;
    for (int i1 = 0; i1 < m; ++i1) {
        for (int i2 = i1 + 1; i2 < m; ++i2) {
            int r_max = 0;
            for (int r = 1; r <= m; ++r) {
                if (C[mod(i1 + r - 1)] != C[mod(i2 + r - 1)]) break;
                if (r >= 2 && G[mod(i1 + r - 2)] != G[mod(i2 + r - 2)]) break;
                r_max = r;
            }
            if (r_max >= 1) {
                int64_t span_sites = 0;
                for (int t = 0; t < r_max - 1; ++t) span_sites += G[mod(i1 + t)];
                int64_t ext_left  = std::min(G[mod(i1 - 1)], G[mod(i2 - 1)]);
                int64_t ext_right = std::min(G[mod(i1 + r_max - 1)], G[mod(i2 + r_max - 1)]);
                freps.push_back({i1, i2, r_max, ext_left + span_sites + ext_right});
            }
        }
    }

    // Check interleaved pairs of forward repeats:
    // Two pairs (a1, a2) and (b1, b2) on the circle are interleaved if moving cyclically from a1,
    // one encounters b1 (or b2), then a2, then b2 (or b1)!
    // Wait: let's be careful when r > 1 — what is the cyclic position of the repeat occurrence?
    // In a 2-switch (Eulerian cycle swap across two interleaved repeat pairs A and B):
    // Let's check using start indices (and verify if distinct resulting map M2 != M.canonical() is formed!):
    // If A occurs at a1, a2 (disjoint from B? Wait: in standard strings, A and B in ...A...B...A...B... CAN overlap each other at their ends, as long as a1 != a2, b1 != b2, and in cyclic order of starts: a1 < b1 < a2 < b2 or a1 < b2 < a2 < b1!).
    // Precompute site coordinates around the circle of circumference C_len
    std::vector<int64_t> pos(m, 0);
    for (int k = 1; k < m; ++k) pos[k] = pos[k - 1] + G[k - 1];
    const int64_t C_len = pos[m - 1] + G[m - 1]; // == total_len + INF

    auto modC = [C_len](int64_t x) {
        int64_t r = x % C_len;
        return r < 0 ? r + C_len : r;
    };

    auto in_cyclic_open_C = [C_len](int64_t start, int64_t x, int64_t end) {
        int64_t d_end = (end - start + C_len) % C_len;
        int64_t d_x   = (x - start + C_len) % C_len;
        return d_x > 0 && d_x < d_end;
    };

    // Cut circle at p1^+, q1^+, p2^+, q2^+ (in cyclic order p1 < q1 < p2 <= q2 around C_len)
    // and swap arc (p1, q1] with arc (p2, q2]. Returns M if result has no INF gap.
    auto swap_continuous_arcs = [&](int64_t p1, int64_t q1, int64_t p2, int64_t q2) -> IntervalMap {
        struct ArcSite { int64_t offset; int color; };
        auto extract_arc = [&](int64_t a, int64_t b, int64_t& len_out) {
            len_out = modC(b - a);
            std::vector<ArcSite> sites;
            if (len_out == 0) return sites;
            for (int k = 0; k < m; ++k) {
                int64_t d = modC(pos[k] - a);
                if (d == 0) d = C_len; // pos[k] == a belongs to (prev, a], NOT (a, b] (unless len_out == C_len)
                if (d >= 1 && d <= len_out) {
                    sites.push_back({d, C[k]});
                }
            }
            std::sort(sites.begin(), sites.end(), [](const ArcSite& x, const ArcSite& y) {
                return x.offset < y.offset;
            });
            return sites;
        };

        int64_t d1, d2, d3, d4;
        auto A1 = extract_arc(p1, q1, d1);
        auto A2 = extract_arc(q1, p2, d2);
        auto A3 = extract_arc(p2, q2, d3);
        auto A4 = extract_arc(q2, p1, d4);
        if (d1 + d2 + d3 + d4 != C_len) return M;
        if (A1.size() + A2.size() + A3.size() + A4.size() != static_cast<size_t>(m)) return M;

        // Concatenate in swapped order: A3, A2, A1, A4
        std::vector<std::pair<int64_t, int>> new_sites;
        new_sites.reserve(m);
        int64_t cur_off = 0;
        auto push_arc = [&](const std::vector<ArcSite>& A, int64_t d) {
            for (const auto& s : A) {
                new_sites.push_back({cur_off + s.offset, s.color});
            }
            cur_off += d;
        };
        push_arc(A3, d3);
        push_arc(A2, d2);
        push_arc(A1, d1);
        push_arc(A4, d4);

        std::vector<int> C2(m);
        std::vector<int64_t> G2(m);
        int inf_pos = -1;
        for (int k = 0; k < m; ++k) {
            C2[k] = new_sites[k].second;
            int64_t next_pos = (k + 1 < m) ? new_sites[k + 1].first : (new_sites[0].first + C_len);
            G2[k] = next_pos - new_sites[k].first;
            if (G2[k] <= 0) return M;
            if (G2[k] == INF) inf_pos = k;
        }
        if (inf_pos == -1) return M;

        IntervalMap res;
        res.colors.reserve(m);
        res.gaps.reserve(m - 1);
        for (int t = 0; t < m; ++t) {
            int idx = mod(inf_pos + 1 + t);
            res.colors.push_back(C2[idx]);
            if (t < m - 1) res.gaps.push_back(G2[idx]);
        }
        return res;
    };

    // Keep only maximal forward repeats (optional speedup, freps is tiny for m <= 10 anyway)
    for (size_t u = 0; u < freps.size(); ++u) {
        for (size_t v = u + 1; v < freps.size(); ++v) {
            int64_t L = std::min(freps[u].eff_len, freps[v].eff_len);
            if (L <= best) continue;

            // Trim each repeat to length L keeping first site strictly inside [1, L-1]
            int64_t ext_l_u = std::min(G[mod(freps[u].i1 - 1)], G[mod(freps[u].i2 - 1)]);
            int64_t ext_l_v = std::min(G[mod(freps[v].i1 - 1)], G[mod(freps[v].i2 - 1)]);
            int64_t cut_u = std::min(ext_l_u, L - 1);
            int64_t cut_v = std::min(ext_l_v, L - 1);

            int64_t s1 = modC(pos[freps[u].i1] - cut_u);
            int64_t s2 = modC(pos[freps[u].i2] - cut_u);
            int64_t t1 = modC(pos[freps[v].i1] - cut_v);
            int64_t t2 = modC(pos[freps[v].i2] - cut_v);

            auto try_swap = [&](int64_t p1, int64_t q1, int64_t p2, int64_t q2) {
                IntervalMap M2 = swap_continuous_arcs(p1, q1, p2, q2);
                if (!(M2.canonical() == M.canonical())) {
                    best = L;
                    return true;
                }
                return false;
            };

            // Case A: 4 strictly interleaved continuous cut points
            if (in_cyclic_open_C(s1, t1, s2) && in_cyclic_open_C(s2, t2, s1)) {
                if (try_swap(s1, t1, s2, t2)) continue;
            }
            if (in_cyclic_open_C(s1, t2, s2) && in_cyclic_open_C(s2, t1, s1)) {
                if (try_swap(s1, t2, s2, t1)) continue;
            }

            // Case B: Shared continuous anchor (3 distinct cut points x -> y -> z around the circle, where z is in both pairs)
            auto try_shared_anchor = [&](int64_t x, int64_t y, int64_t z) {
                if (x == y || y == z || z == x) return false;
                if (in_cyclic_open_C(x, y, z)) {
                    return try_swap(x, y, z, z);
                } else {
                    // cyclic order is x -> z -> y, i.e., y -> x -> z
                    return try_swap(y, x, z, z);
                }
            };
            if (s1 == t1 && try_shared_anchor(s2, t2, s1)) continue;
            if (s1 == t2 && try_shared_anchor(s2, t1, s1)) continue;
            if (s2 == t1 && try_shared_anchor(s1, t2, s2)) continue;
            if (s2 == t2 && try_shared_anchor(s1, t1, s2)) continue;
        }
    }

    return best;
}

int main() {
    std::mt19937_64 rng(20261227);
    int total_tests = 0;
    int exact_matches = 0;
    int mismatches = 0;

    auto test_map = [&](const IntervalMap& M, const std::string& label) {
        total_tests++;
        IntervalMap alt;
        int64_t w_exact = exact_W_star(M, &alt);
        int64_t w_pred  = predicted_W_star_formula(M);
        if (w_exact == w_pred) {
            exact_matches++;
        } else {
            mismatches++;
            if (mismatches <= 15) {
                std::cout << "[MISMATCH #" << mismatches << "] (" << label << ")\n  Colors: ";
                for (int c : M.colors) std::cout << c << " ";
                std::cout << "\n  Gaps:   ";
                for (int64_t g : M.gaps) std::cout << g << " ";
                std::cout << "\n  exact_W* = " << w_exact << ", pred_W* = " << w_pred << "\n";
                if (!alt.colors.empty()) {
                    std::cout << "  Alt Colors: ";
                    for (int c : alt.colors) std::cout << c << " ";
                    std::cout << "\n  Alt Gaps:   ";
                    for (int64_t g : alt.gaps) std::cout << g << " ";
                    std::cout << "\n";
                }
            }
        }
    };

    // Handcrafted test cases first
    test_map({{1, 1, 1, 1, 1}, {10, 3, 7, 11}}, "hand-5site");
    test_map({{1, 1, 1, 1}, {10, 4, 8}}, "hand-4site");
    test_map({{1, 1, 1, 1, 1, 1, 1, 1, 1}, {2, 10, 3, 4, 5, 3, 10, 6}}, "hand-inv-ext19");

    // Random structured and unstructured maps (8000 trials)
    for (int trial = 0; trial < 8000; ++trial) {
        int m = 3 + (trial % 8); // 3 to 10 sites
        int num_colors = 1 + (trial % 4); // 1 to 4 colors
        int max_g = (trial % 3 == 0) ? 3 : ((trial % 3 == 1) ? 8 : 20);
        IntervalMap M;
        for (int i = 0; i < m; ++i) {
            M.colors.push_back(1 + static_cast<int>(rng() % num_colors));
            if (i < m - 1) M.gaps.push_back(1 + static_cast<int64_t>(rng() % max_g));
        }
        test_map(M, "random-" + std::to_string(trial));
    }

    // Adversarial periodic / palindromic / tandem / inverted repeat maps (4000 trials)
    for (int trial = 0; trial < 4000; ++trial) {
        int m = 5 + (trial % 6); // 5 to 10 sites
        IntervalMap M;
        std::vector<int> motif_c = {1, 2};
        std::vector<int64_t> motif_g = {1 + static_cast<int64_t>(rng() % 5), 1 + static_cast<int64_t>(rng() % 5)};
        for (int i = 0; i < m; ++i) {
            if (rng() % 4 == 0) M.colors.push_back(1 + static_cast<int>(rng() % 2));
            else M.colors.push_back(motif_c[i % 2]);
            if (i < m - 1) {
                if (rng() % 3 == 0) M.gaps.push_back(1 + static_cast<int64_t>(rng() % 6));
                else M.gaps.push_back(motif_g[i % 2]);
            }
        }
        test_map(M, "adversarial-" + std::to_string(trial));
    }

    std::cout << "Probe A Summary: " << exact_matches << " / " << total_tests
              << " exact matches (" << mismatches << " mismatches).\n";
    return 0;
}
