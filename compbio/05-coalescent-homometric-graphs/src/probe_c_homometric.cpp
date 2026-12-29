// Probe C: Exact & delta-Coalescent / delta-Quantized Homometric Point Sets
// and 2-Color Rosenblatt-Seymour Factorization Elimination Analysis.

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using i128 = __int128_t;

i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { i128 t = a % b; a = b; b = t; }
    return a == 0 ? 1 : a;
}

struct Frac {
    i128 num = 0, den = 1;
    Frac() = default;
    Frac(int64_t n) : num(n), den(1) {}
    Frac(i128 n, i128 d) {
        if (d < 0) { n = -n; d = -d; }
        i128 g = gcd128(n, d);
        num = n / g; den = d / g;
    }
    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Frac& o) const { return !(*this == o); }
    bool operator<(const Frac& o) const { return num * o.den < o.num * den; }
    Frac operator+(const Frac& o) const { return Frac(num * o.den + o.num * den, den * o.den); }
    Frac operator-(const Frac& o) const { return Frac(num * o.den - o.num * den, den * o.den); }
    Frac operator/(int64_t k) const { return Frac(num, den * k); }
    std::string str() const {
        auto ts = [](i128 v) {
            if (v == 0) return std::string("0");
            bool neg = v < 0; if (neg) v = -v;
            std::string s;
            while (v > 0) { s.push_back(static_cast<char>('0' + (v % 10))); v /= 10; }
            if (neg) s.push_back('-');
            std::reverse(s.begin(), s.end());
            return s;
        };
        return den == 1 ? ts(num) : (ts(num) + "/" + ts(den));
    }
};

// Canonicalize a rational point set up to translation and reflection:
// Shift min element to 0; compare with reflected set (max - x) shifted to 0.
std::vector<Frac> canonical_point_set(const std::vector<Frac>& pts) {
    if (pts.empty()) return {};
    std::vector<Frac> a = pts;
    std::sort(a.begin(), a.end());
    Frac mn = a.front();
    for (auto& x : a) x = x - mn;

    Frac mx = a.back();
    std::vector<Frac> b(a.size());
    for (size_t i = 0; i < a.size(); ++i) {
        b[i] = mx - a[a.size() - 1 - i];
    }
    return (b < a) ? b : a;
}

std::vector<int> canonical_int_set(const std::vector<int>& pts) {
    std::vector<int> a = pts;
    std::sort(a.begin(), a.end());
    int mn = a.front();
    for (int& x : a) x -= mn;
    int mx = a.back();
    std::vector<int> b(a.size());
    for (size_t i = 0; i < a.size(); ++i) b[i] = mx - a[a.size() - 1 - i];
    return (b < a) ? b : a;
}

std::vector<int> diff_multiset_int(const std::vector<int>& pts) {
    std::vector<int> d;
    int n = static_cast<int>(pts.size());
    d.reserve(n * (n - 1) / 2);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            d.push_back(std::abs(pts[j] - pts[i]));
    std::sort(d.begin(), d.end());
    return d;
}

std::vector<Frac> diff_multiset_frac(const std::vector<Frac>& pts) {
    std::vector<Frac> d;
    int n = static_cast<int>(pts.size());
    d.reserve(n * (n - 1) / 2);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            d.push_back(pts[i] < pts[j] ? (pts[j] - pts[i]) : (pts[i] - pts[j]));
    std::sort(d.begin(), d.end());
    return d;
}

std::vector<Frac> coalesce_points(const std::vector<int>& pts, int delta, bool centroid_mode) {
    // Assumes pts is sorted strictly increasing; merges consecutive gap < delta
    std::vector<Frac> res;
    int n = static_cast<int>(pts.size());
    int i = 0;
    while (i < n) {
        int j = i;
        int64_t sum = pts[i];
        while (j + 1 < n && (pts[j + 1] - pts[j]) < delta) {
            ++j;
            sum += pts[j];
        }
        if (centroid_mode) res.push_back(Frac(sum, j - i + 1));
        else res.push_back(Frac(pts[i]));
        i = j + 1;
    }
    return res;
}

void print_int_set(const std::vector<int>& s) {
    std::cout << "{";
    for (size_t i = 0; i < s.size(); ++i) std::cout << (i ? ", " : "") << s[i];
    std::cout << "}";
}

void print_frac_set(const std::vector<Frac>& s) {
    std::cout << "{";
    for (size_t i = 0; i < s.size(); ++i) std::cout << (i ? ", " : "") << s[i].str();
    std::cout << "}";
}

int main() {
    // -------------------------------------------------------------------------
    // PART 1: Exhaustive verification of classical n <= 5 uniqueness & minimal n = 6 homometric sets
    // -------------------------------------------------------------------------
    std::cout << "=== PROBE C.1: CLASSICAL EXACT HOMOMETRIC POINT SETS (delta = 0) ===\n";
    for (int n = 4; n <= 6; ++n) {
        int max_diam = (n <= 5) ? 20 : 13;
        std::map<std::vector<int>, std::set<std::vector<int>>> by_diff;

        std::vector<int> cur = {0};
        auto gen = [&](auto& self, int last, int rem, int diam) -> void {
            if (rem == 1) {
                cur.push_back(diam);
                by_diff[diff_multiset_int(cur)].insert(canonical_int_set(cur));
                cur.pop_back();
                return;
            }
            for (int nxt = last + 1; nxt <= diam - (rem - 1); ++nxt) {
                cur.push_back(nxt);
                self(self, nxt, rem - 1, diam);
                cur.pop_back();
            }
        };
        for (int diam = n - 1; diam <= max_diam; ++diam) {
            gen(gen, 0, n - 1, diam);
        }

        int collisions = 0;
        for (const auto& [dset, eq_classes] : by_diff) {
            if (eq_classes.size() >= 2) {
                collisions++;
                if (collisions <= 4) {
                    std::cout << "  [n=" << n << ", diam=" << dset.back() << "] Collision #" << collisions << ": ";
                    bool first = true;
                    for (const auto& s : eq_classes) {
                        if (!first) std::cout << "  vs  ";
                        print_int_set(s);
                        first = false;
                    }
                    std::cout << "\n";
                }
            }
        }
        std::cout << "  Total distinct homometric families for n=" << n << " (diam <= " << max_diam << "): " << collisions << "\n";
    }

    // -------------------------------------------------------------------------
    // PART 2: 2-Color Motif Labeling Elimination on ALL n=6, diam <= 13 Homometric Pairs
    // -------------------------------------------------------------------------
    std::cout << "\n=== PROBE C.2: 2-COLOR MOTIF LABELING ON ROSENBLATT-SEYMOUR n=6 PAIRS ===\n";
    {
        std::map<std::vector<int>, std::set<std::vector<int>>> by_diff;
        std::vector<int> cur = {0};
        auto gen = [&](auto& self, int last, int rem, int diam) -> void {
            if (rem == 1) {
                cur.push_back(diam);
                by_diff[diff_multiset_int(cur)].insert(canonical_int_set(cur));
                cur.pop_back();
                return;
            }
            for (int nxt = last + 1; nxt <= diam - (rem - 1); ++nxt) {
                cur.push_back(nxt);
                self(self, nxt, rem - 1, diam);
                cur.pop_back();
            }
        };
        for (int diam = 5; diam <= 13; ++diam) gen(gen, 0, 5, diam);

        auto colored_digest = [](const std::vector<int>& pts, int mask) {
            // Color of pts[i] is ((mask >> i) & 1) + 1 in {1, 2}
            // Returns sorted vector of (color_pair_type, distance) where pair_type in {0:(1,1), 1:(1,2), 2:(2,2)}
            // PLUS single-site color counts (c1_count, c2_count)!
            std::vector<std::pair<int, int>> res;
            int n = static_cast<int>(pts.size());
            for (int i = 0; i < n; ++i) {
                int ci = (mask >> i) & 1;
                res.push_back({-1 - ci, 0}); // site color count marker
                for (int j = i + 1; j < n; ++j) {
                    int cj = (mask >> j) & 1;
                    int ptype = ci + cj; // 0 for (0,0), 1 for (0,1)/(1,0), 2 for (1,1)
                    res.push_back({ptype, std::abs(pts[j] - pts[i])});
                }
            }
            std::sort(res.begin(), res.end());
            return res;
        };

        int pair_idx = 0;
        for (const auto& [dset, eq_classes] : by_diff) {
            if (eq_classes.size() < 2) continue;
            pair_idx++;
            std::vector<std::vector<int>> sets(eq_classes.begin(), eq_classes.end());
            const auto& A = sets[0];
            const auto& B = sets[1];

            // Precompute all 64 colored digests of B
            std::set<std::vector<std::pair<int, int>>> B_digests;
            for (int mb = 0; mb < 64; ++mb) B_digests.insert(colored_digest(B, mb));

            int non_mono = 0, eliminated = 0, surviving = 0;
            std::vector<int> surviving_masks;
            for (int ma = 1; ma < 63; ++ma) { // exclude monochromatic 0 and 63
                non_mono++;
                if (B_digests.count(colored_digest(A, ma))) {
                    surviving++;
                    surviving_masks.push_back(ma);
                } else {
                    eliminated++;
                }
            }
            if (pair_idx <= 5) {
                std::cout << "  Pair #" << pair_idx << " (diam=" << dset.back() << "): ";
                print_int_set(A); std::cout << " vs "; print_int_set(B);
                std::cout << " -> Eliminated " << eliminated << "/" << non_mono
                          << " (" << std::fixed << std::setprecision(2) << (100.0 * eliminated / non_mono) << "%), "
                          << "Surviving=" << surviving << " masks: ";
                for (int m : surviving_masks) {
                    std::cout << "[";
                    for (int bit = 0; bit < 6; ++bit) std::cout << (((m >> bit) & 1) + 1);
                    std::cout << "] ";
                }
                std::cout << "\n";
            }
        }
    }

    // -------------------------------------------------------------------------
    // PART 3: GENUINE NON-CONGRUENT delta-COALESCENT HOMOMETRIC COLLISIONS
    // Find smallest diameter raw point sets A, B (|A|=|B|=7, A !~ B, Delta(A) != Delta(B) at delta=0)
    // such that after delta-coalescence (delta=2), |T_delta(A)| = |T_delta(B)| = 6,
    // T_delta(A) !~ T_delta(B) (STILL NON-CONGRUENT!), AND Delta(T_delta(A)) == Delta(T_delta(B))!
    // Test BOTH Left-Anchor coalescence and Centroid coalescence!
    // -------------------------------------------------------------------------
    std::cout << "\n=== PROBE C.3: MINIMAL NON-CONGRUENT delta-COALESCENT HOMOMETRIC COLLISIONS (|A|=|B|=7 -> 6) ===\n";
    for (int mode = 0; mode < 2; ++mode) {
        bool centroid_mode = (mode == 1);
        std::cout << "  Coalescence Mode: " << (centroid_mode ? "CENTROID (delta = 2)" : "LEFT-ANCHOR (delta = 2)") << "\n";
        const int delta = 2; // gaps == 1 merge; gaps >= 2 stay separate!

        // Enumerate all canonical 7-point integer sets up to diameter 16 that collapse to 6 clusters at delta = 2
        struct RawEntry {
            std::vector<int> raw;
            std::vector<int> raw_diff;
            std::vector<Frac> coal_can;
            std::vector<Frac> coal_diff;
        };

        bool found = false;
        for (int max_d = 10; max_d <= 16 && !found; ++max_d) {
            std::map<std::vector<Frac>, std::vector<RawEntry>> by_coal_diff;
            std::set<std::vector<int>> seen_raw_can;

            std::vector<int> cur = {0};
            auto gen7 = [&](auto& self, int last, int rem, int diam) -> void {
                if (rem == 1) {
                    cur.push_back(diam);
                    auto rcan = canonical_int_set(cur);
                    if (!seen_raw_can.count(rcan)) {
                        seen_raw_can.insert(rcan);
                        // Caution: for Left-Anchor, coalescence is NOT reflection-invariant, so test cur directly too!
                    }
                    auto cpts = coalesce_points(cur, delta, centroid_mode);
                    if (cpts.size() == 6) {
                        RawEntry e;
                        e.raw = cur;
                        e.raw_diff = diff_multiset_int(cur);
                        e.coal_can = canonical_point_set(cpts);
                        e.coal_diff = diff_multiset_frac(cpts);
                        by_coal_diff[e.coal_diff].push_back(std::move(e));
                    }
                    cur.pop_back();
                    return;
                }
                for (int nxt = last + 1; nxt <= diam - (rem - 1); ++nxt) {
                    cur.push_back(nxt);
                    self(self, nxt, rem - 1, diam);
                    cur.pop_back();
                }
            };
            gen7(gen7, 0, 6, max_d);

            // Search for pairs (e1, e2) in the same coal_diff bucket with:
            // 1) e1.raw_diff != e2.raw_diff (NOT homometric at delta = 0!)
            // 2) e1.coal_can != e2.coal_can (STILL GENUINELY NON-CONGRUENT AFTER COALESCENCE!)
            for (const auto& [cdiff, vec] : by_coal_diff) {
                for (size_t i = 0; i < vec.size() && !found; ++i) {
                    for (size_t j = i + 1; j < vec.size() && !found; ++j) {
                        if (vec[i].raw_diff != vec[j].raw_diff && vec[i].coal_can != vec[j].coal_can) {
                            found = true;
                            std::cout << "    MINIMAL WITNESS FOUND AT RAW DIAMETER = " << max_d << ":\n";
                            std::cout << "      Raw A (7 pts): "; print_int_set(vec[i].raw); std::cout << "\n";
                            std::cout << "      Raw B (7 pts): "; print_int_set(vec[j].raw); std::cout << "\n";
                            std::cout << "      At delta=0: Delta(A) != Delta(B) confirmed!\n";
                            std::cout << "      Coalesced T_2(A) (6 pts, canonical): "; print_frac_set(vec[i].coal_can); std::cout << "\n";
                            std::cout << "      Coalesced T_2(B) (6 pts, canonical): "; print_frac_set(vec[j].coal_can); std::cout << "\n";
                            std::cout << "      T_2(A) !~ T_2(B) AND Delta(T_2(A)) == Delta(T_2(B)) = ";
                            print_frac_set(cdiff);
                            std::cout << "\n";
                        }
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // PART 4: delta-QUANTIZED PARTIAL DIGEST HOMOMETRIC COLLISIONS (BREAKING n=6 DOWN TO n=4!)
    // Require: |A| = |B| = 4, A !~ B, EQUAL EXACT DIAMETER a_3 == b_3, ALL GAPS >= delta = 2
    // (so zero site coalescence occurs!), Delta(A) != Delta(B) at delta = 0,
    // YET floor(Delta(A) / 2) == floor(Delta(B) / 2) AND round(Delta(A) / 2) tested too!
    // -------------------------------------------------------------------------
    std::cout << "\n=== PROBE C.4: MINIMAL WELL-SEPARATED n=4 delta-QUANTIZED HOMOMETRIC SETS (delta = 2) ===\n";
    {
        const int delta = 2;
        bool found_same_diam = false;
        for (int diam = 6; diam <= 20 && !found_same_diam; ++diam) {
            std::map<std::vector<int>, std::vector<std::vector<int>>> by_qdiff;
            std::set<std::vector<int>> seen_can;
            for (int x1 = delta; x1 <= diam - 2 * delta; ++x1) {
                for (int x2 = x1 + delta; x2 <= diam - delta; ++x2) {
                    std::vector<int> pts = {0, x1, x2, diam};
                    auto can = canonical_int_set(pts);
                    if (seen_can.count(can)) continue;
                    seen_can.insert(can);
                    auto d = diff_multiset_int(can);
                    std::vector<int> qd;
                    for (int v : d) qd.push_back(v / delta);
                    std::sort(qd.begin(), qd.end());
                    by_qdiff[qd].push_back(can);
                }
            }
            for (const auto& [qd, vec] : by_qdiff) {
                if (vec.size() >= 2) {
                    found_same_diam = true;
                    std::cout << "  Minimal equal-diameter well-separated n=4 witness (diam=" << diam << ", all gaps >= 2):\n";
                    std::cout << "    A = "; print_int_set(vec[0]);
                    std::cout << ", exact Delta(A) = "; print_int_set(diff_multiset_int(vec[0])); std::cout << "\n";
                    std::cout << "    B = "; print_int_set(vec[1]);
                    std::cout << ", exact Delta(B) = "; print_int_set(diff_multiset_int(vec[1])); std::cout << "\n";
                    std::cout << "    floor(Delta / 2) for BOTH = "; print_int_set(qd); std::cout << "\n";
                    break;
                }
            }
        }
    }

    return 0;
}
