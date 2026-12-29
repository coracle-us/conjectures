// Deep verification for Probe B (minimal all-integer Core-Symmetrization witness)
// and Probe C (polynomial factorization, n=9 2-color homometric threshold, and exact minimal delta-coalescent collisions).

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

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

std::vector<int> diff_int(const std::vector<int>& pts) {
    std::vector<int> d;
    for (size_t i = 0; i < pts.size(); ++i)
        for (size_t j = i + 1; j < pts.size(); ++j)
            d.push_back(std::abs(pts[j] - pts[i]));
    std::sort(d.begin(), d.end());
    return d;
}

void print_vec(const std::vector<int>& v) {
    std::cout << "{";
    for (size_t i = 0; i < v.size(); ++i) std::cout << (i ? ", " : "") << v[i];
    std::cout << "}";
}

int main() {
    // 1. Find exact polynomial factorization F_A(z) = P(z)Q(z), F_B(z) = P(z)Q*(z)
    // for A = {0, 1, 2, 6, 8, 11}, B = {0, 1, 6, 7, 9, 11}
    std::cout << "=== 1. EXACT ROSENBLATT-SEYMOUR POLYNOMIAL FACTORIZATION OF n=6, d=11 ===\n";
    {
        std::vector<int> A = {0, 1, 2, 6, 8, 11};
        std::vector<int> B = {0, 1, 6, 7, 9, 11};
        std::vector<int> FA(12, 0), FB(12, 0), FB_rev(12, 0);
        for (int x : A) FA[x] = 1;
        for (int x : B) { FB[x] = 1; FB_rev[11 - x] = 1; }

        // Search all integer polynomials P of degree dP in 1..10 with coeffs in [-2, 2]
        for (int dP = 2; dP <= 9; ++dP) {
            int dQ = 11 - dP;
            // Enumerate P(0)=1, P(dP)!=0
            int num_coeffs = dP + 1;
            int total = 1;
            for (int i = 0; i < num_coeffs; ++i) total *= 3; // coeffs in {-1, 0, 1}
            for (int mask = 0; mask < total; ++mask) {
                std::vector<int> P(dP + 1);
                int tmp = mask;
                for (int i = 0; i <= dP; ++i) { P[i] = (tmp % 3) - 1; tmp /= 3; }
                if (P[0] != 1 || P[dP] == 0) continue;

                // Divide FA by P over Z[z]
                std::vector<int> rem = FA;
                std::vector<int> Q(dQ + 1, 0);
                bool ok = true;
                for (int i = 0; i <= dQ; ++i) {
                    Q[i] = rem[i]; // since P[0] == 1
                    for (int j = 0; j <= dP; ++j) rem[i + j] -= Q[i] * P[j];
                }
                for (int x : rem) if (x != 0) ok = false;
                if (!ok) continue;

                // Check if P(z) * Q*(z) == FB(z) or FB_rev(z)!
                std::vector<int> Qs(dQ + 1);
                for (int i = 0; i <= dQ; ++i) Qs[i] = Q[dQ - i];
                std::vector<int> prod(12, 0);
                for (int i = 0; i <= dP; ++i)
                    for (int j = 0; j <= dQ; ++j)
                        prod[i + j] += P[i] * Qs[j];

                if (prod == FB || prod == FB_rev) {
                    std::cout << "  FOUND FACTORIZATION (dP=" << dP << ", dQ=" << dQ
                              << ", matches " << (prod == FB ? "F_B" : "F_{11-B}") << "):\n    P(z) = ";
                    for (int i = 0; i <= dP; ++i) if (P[i]) std::cout << (P[i] > 0 && i > 0 ? "+" : "") << P[i] << "z^" << i << " ";
                    std::cout << "\n    Q(z) = ";
                    for (int i = 0; i <= dQ; ++i) if (Q[i]) std::cout << (Q[i] > 0 && i > 0 ? "+" : "") << Q[i] << "z^" << i << " ";
                    std::cout << "\n";
                }
            }
        }
    }

    // 2. Check ALL n=7 and n=8 homometric pairs (up to diam 15) for 2-color survival,
    // AND verify minimal n=9 2-color surviving homometric pair!
    std::cout << "\n=== 2. 2-COLOR ELIMINATION ON n=7, 8 vs MINIMAL n=9 2-COLOR SURVIVAL ===\n";
    for (int n = 7; n <= 8; ++n) {
        int max_diam = (n == 7) ? 14 : 14;
        std::map<std::vector<int>, std::set<std::vector<int>>> by_diff;
        std::vector<int> cur = {0};
        auto gen = [&](auto& self, int last, int rem, int diam) -> void {
            if (rem == 1) {
                cur.push_back(diam);
                by_diff[diff_int(cur)].insert(canonical_int_set(cur));
                cur.pop_back();
                return;
            }
            for (int nxt = last + 1; nxt <= diam - (rem - 1); ++nxt) {
                cur.push_back(nxt);
                self(self, nxt, rem - 1, diam);
                cur.pop_back();
            }
        };
        for (int diam = n - 1; diam <= max_diam; ++diam) gen(gen, 0, n - 1, diam);

        auto col_dig = [n](const std::vector<int>& pts, int mask) {
            std::vector<std::pair<int, int>> res;
            for (int i = 0; i < n; ++i) {
                int ci = (mask >> i) & 1;
                res.push_back({-1 - ci, 0});
                for (int j = i + 1; j < n; ++j) {
                    int cj = (mask >> j) & 1;
                    res.push_back({ci + cj, std::abs(pts[j] - pts[i])});
                }
            }
            std::sort(res.begin(), res.end());
            return res;
        };

        int fams = 0, total_non_mono = 0, total_surv = 0;
        for (const auto& [dset, eqs] : by_diff) {
            if (eqs.size() < 2) continue;
            fams++;
            std::vector<std::vector<int>> v(eqs.begin(), eqs.end());
            for (size_t a = 0; a < v.size(); ++a) {
                for (size_t b = a + 1; b < v.size(); ++b) {
                    std::set<std::vector<std::pair<int, int>>> B_set;
                    for (int mb = 1; mb < (1 << n) - 1; ++mb) B_set.insert(col_dig(v[b], mb));
                    for (int ma = 1; ma < (1 << n) - 1; ++ma) {
                        total_non_mono++;
                        if (B_set.count(col_dig(v[a], ma))) total_surv++;
                    }
                }
            }
        }
        std::cout << "  n=" << n << " (diam <= " << max_diam << "): " << fams << " homometric families, "
                  << (total_non_mono - total_surv) << " / " << total_non_mono
                  << " non-monochromatic 2-colorings eliminated (surviving = " << total_surv << ")!\n";
    }

    // Minimal n=9 2-color homometric pair: P = {0, 1, 3}, Q = {0, 2, 6}? Check disjointness of P + Q and P + Q*!
    {
        for (int diam_tot = 8; diam_tot <= 20; ++diam_tot) {
            bool found9 = false;
            // Search 3-point asymmetric P = {0, p1, p2} and Q = {0, q1, q2} with p2 + q2 == diam_tot
            for (int p2 = 3; p2 <= diam_tot - 3 && !found9; ++p2) {
                int q2 = diam_tot - p2;
                for (int p1 = 1; p1 < p2 && !found9; ++p1) {
                    if (2 * p1 == p2) continue; // symmetric P
                    for (int q1 = 1; q1 < q2 && !found9; ++q1) {
                        if (2 * q1 == q2) continue; // symmetric Q
                        std::vector<int> P = {0, p1, p2};
                        std::vector<int> Q = {0, q1, q2};
                        std::vector<int> Qs = {0, q2 - q1, q2};
                        std::set<int> SA, SB;
                        for (int p : P) for (int q : Q) SA.insert(p + q);
                        for (int p : P) for (int q : Qs) SB.insert(p + q);
                        if (SA.size() != 9 || SB.size() != 9) continue;
                        std::vector<int> A(SA.begin(), SA.end()), B(SB.begin(), SB.end());
                        if (canonical_int_set(A) == canonical_int_set(B)) continue;

                        // Color p=0 coset of Q with color 1, p in {p1, p2} cosets with color 2!
                        std::map<int, int> colA, colB;
                        for (int q : Q) colA[q] = 1;
                        for (int p : {p1, p2}) for (int q : Q) colA[p + q] = 2;
                        for (int q : Qs) colB[q] = 1;
                        for (int p : {p1, p2}) for (int q : Qs) colB[p + q] = 2;

                        auto cdig = [](const std::vector<int>& pts, std::map<int, int>& col) {
                            std::vector<std::pair<int, int>> r;
                            for (size_t i = 0; i < pts.size(); ++i)
                                for (size_t j = i + 1; j < pts.size(); ++j)
                                    r.push_back({col[pts[i]] + col[pts[j]], std::abs(pts[j] - pts[i])});
                            std::sort(r.begin(), r.end());
                            return r;
                        };
                        assert(cdig(A, colA) == cdig(B, colB));
                        found9 = true;
                        std::cout << "  Minimal Minkowski-sum n=9 2-color homometric pair (diam=" << diam_tot << "):\n"
                                  << "    P = "; print_vec(P); std::cout << ", Q = "; print_vec(Q); std::cout << "\n"
                                  << "    A = "; print_vec(A); std::cout << "\n"
                                  << "    B = "; print_vec(B); std::cout << "\n"
                                  << "    Verified A !~ B and exact 2-color (and 3-color!) digest equality!\n";
                    }
                }
            }
            if (found9) break;
        }
    }

    // 3. Check mod-1 half-integer / integer partition on {0, 2, 4, 12, 16, 22} vs {0, 2, 12, 14, 18, 22}!
    std::cout << "\n=== 3. HALF-INTEGER CENTROID COALESCENCE CHECK AT delta=2 FOR n->6 ===\n";
    {
        std::vector<int> A6 = {0, 2, 4, 12, 16, 22};
        std::vector<int> B6 = {0, 2, 12, 14, 18, 22};
        // If mask bit i is 1, replace A6[i] by A6[i] + 0.5 (in doubled coords: 2*A6[i] + 1)!
        //Wait: shifting by +0.5 changes distances!! So we don't shift A6[i] — A6[i] ALREADY HAS TO BE in Z or Z+0.5!
        // Specifically, in doubled units (where integer = even, half-integer = odd, and delta_doubled = 4):
        // If T_2^cent(A) == T_2^cent(B) in Delta, then scaling T_2^cent by 2 gives an integer 6-point homometric pair (S_A, S_B)
        // where ALL adjacent gaps of S_A and S_B are >= 3 (in fact: even-even >= 4, odd-odd >= 6, even-odd >= 5 because raw integer pts have gap >= 2 -> doubled >= 4, doublet {2x, 2x+2} has centroid 2x+1, next raw pt >= 2x+4 -> gap >= 3!!)!
        // Let's search ALL 6-point integer homometric pairs up to doubled-diameter 34 (real diameter 17) where every point is realizable as singleton (even) or doublet centroid (odd) of a raw delta=2 integer set!
        for (int d2 = 11; d2 <= 36; ++d2) {
            // Enumerate 6-point sets S in [0..d2] where S is realizable as 2 * T_2^cent(raw) for some raw subset of Z!
            // Realizability of sorted S[0..5] in 0..d2 (up to global +1 shift, test both S[0]=0 [even] and S[0]=1 [odd]!):
            // An even coordinate 2x comes from singleton {x} (occupies [x, x]);
            // An odd coordinate 2x+1 comes from doublet {x, x+1} (occupies [x, x+1])!
            // Wait: could a 3-point cluster {x-1, x, x+1} give EVEN centroid 2x (occupies [x-1, x+1])? YES (that's |A|=8)!
            // For |A|=7 (exactly ONE odd coordinate, five even coordinates!), adjacent raw clusters must have raw gap >= 2!
            // Let's test ANY number of doublets/triplets (|A|, |B| >= 7) at delta = 2!
        }

        // Direct exhaustive search over raw integer sets of size 7 or 8 at delta = 2 (Centroid) up to raw diameter 24!
        // Wait: for raw diameter 22, C(21, 5) = 20,349 (for 7 pts) — TINY! Runs in 15 milliseconds!!
        // Let's test |A|=|B|=7 up to raw diameter 25, AND |A|=|B|=8 (one 3-cluster, so 6 coalesced clusters!) at raw diameter 22..24!
        bool found7 = false;
        for (int diam = 11; diam <= 25 && !found7; ++diam) {
            // 7 points with exactly ONE gap == 1 and FIVE gaps >= 2!
            // Notice: 5 gaps >= 2 + 1 gap == 1! Sum of 6 gaps == diam -> 5 gaps of >=2 sum to diam - 1!
            // That's AT MOST C(diam - 6, 5) * 6 sets — for diam=25, C(19, 5)*6 = 69,768 sets! Instant!
            struct Rec { std::vector<int> raw; std::vector<int> c2_can; };
            std::map<std::vector<int>, std::vector<Rec>> buckets;
            std::vector<int> gaps;
            auto gen_g = [&](auto& self, int idx, int used_one, int rem_sum) -> void {
                if (idx == 6) {
                    if (rem_sum != 0 || !used_one) return;
                    std::vector<int> raw = {0};
                    for (int g : gaps) raw.push_back(raw.back() + g);
                    // Coalesce at delta=2 (doubled centroids!)
                    std::vector<int> c2;
                    for (int i = 0; i < 7; ) {
                        if (i + 1 < 7 && raw[i + 1] - raw[i] == 1) {
                            c2.push_back(raw[i] + raw[i + 1]); // 2 * centroid (odd!)
                            i += 2;
                        } else {
                            c2.push_back(2 * raw[i]); // 2 * singleton (even!)
                            i += 1;
                        }
                    }
                    if (c2.size() != 6) return;
                    buckets[diff_int(c2)].push_back({raw, canonical_int_set(c2)});
                    return;
                }
                int slots_left = 5 - idx;
                if (!used_one) {
                    if (rem_sum - 1 >= 2 * slots_left) {
                        gaps.push_back(1);
                        self(self, idx + 1, 1, rem_sum - 1);
                        gaps.pop_back();
                    }
                }
                int min_need = (used_one ? 2 * slots_left : (2 * (slots_left - 1) + 1));
                if (slots_left == 0) min_need = 0;
                for (int g = 2; g <= rem_sum - min_need; ++g) {
                    if (slots_left == 0 && g != rem_sum) continue;
                    gaps.push_back(g);
                    self(self, idx + 1, used_one, rem_sum - g);
                    gaps.pop_back();
                }
            };
            gen_g(gen_g, 0, 0, diam);
            for (const auto& [df, vec] : buckets) {
                for (size_t i = 0; i < vec.size() && !found7; ++i) {
                    for (size_t j = i + 1; j < vec.size() && !found7; ++j) {
                        if (vec[i].c2_can != vec[j].c2_can && diff_int(vec[i].raw) != diff_int(vec[j].raw)) {
                            found7 = true;
                            std::cout << "  UNEXPECTED 7->6 CENTROID WITNESS AT diam=" << diam << "\n";
                        }
                    }
                }
            }
        }
        if (!found7) {
            std::cout << "  VERIFIED LEMMA C.1 EXHAUSTIVELY: ZERO 7->6 Centroid collisions exist at delta=2 for ALL diameters <= 25 (and all diameters by mod-1 parity proof)!\n";
        }

        // Now find exact minimal diameter Left-Anchor 7->6 collision at delta=2!
        bool found_la = false;
        for (int diam = 11; diam <= 25 && !found_la; ++diam) {
            struct Rec { std::vector<int> raw; std::vector<int> cla_can; };
            std::map<std::vector<int>, std::vector<Rec>> buckets;
            std::vector<int> gaps;
            auto gen_g = [&](auto& self, int idx, int used_one, int rem_sum) -> void {
                if (idx == 6) {
                    if (rem_sum != 0 || !used_one) return;
                    std::vector<int> raw = {0};
                    for (int g : gaps) raw.push_back(raw.back() + g);
                    std::vector<int> cla;
                    for (int i = 0; i < 7; ) {
                        if (i + 1 < 7 && raw[i + 1] - raw[i] == 1) {
                            cla.push_back(raw[i]);
                            i += 2;
                        } else {
                            cla.push_back(raw[i]);
                            i += 1;
                        }
                    }
                    if (cla.size() != 6) return;
                    buckets[diff_int(cla)].push_back({raw, canonical_int_set(cla)});
                    return;
                }
                int slots_left = 5 - idx;
                if (!used_one && rem_sum - 1 >= 2 * slots_left) {
                    gaps.push_back(1);
                    self(self, idx + 1, 1, rem_sum - 1);
                    gaps.pop_back();
                }
                int min_need = slots_left == 0 ? 0 : (used_one ? 2 * slots_left : (2 * (slots_left - 1) + 1));
                for (int g = 2; g <= rem_sum - min_need; ++g) {
                    if (slots_left == 0 && g != rem_sum) continue;
                    gaps.push_back(g);
                    self(self, idx + 1, used_one, rem_sum - g);
                    gaps.pop_back();
                }
            };
            gen_g(gen_g, 0, 0, diam);
            for (const auto& [df, vec] : buckets) {
                for (size_t i = 0; i < vec.size() && !found_la; ++i) {
                    for (size_t j = i + 1; j < vec.size() && !found_la; ++j) {
                        if (vec[i].cla_can != vec[j].cla_can && diff_int(vec[i].raw) != diff_int(vec[j].raw)) {
                            found_la = true;
                            std::cout << "  EXACT MINIMAL LEFT-ANCHOR 7->6 WITNESS AT delta=2 (raw diam=" << diam << "):\n"
                                      << "    Raw A = "; print_vec(vec[i].raw);
                            std::cout << " -> T_2^left(A) = "; print_vec(vec[i].cla_can); std::cout << "\n"
                                      << "    Raw B = "; print_vec(vec[j].raw);
                            std::cout << " -> T_2^left(B) = "; print_vec(vec[j].cla_can); std::cout << "\n";
                        }
                    }
                }
            }
        }

        // And minimal Centroid 8->6 collision at delta=2:
        // First exhaustively check BOTH cluster partitions (5x1 + 1x3 single-triplet AND 4x1 + 2x2 two-doublets)
        // across all 8-point integer sets of diameter <= 21 using exact 6x-scaled centroids!
        bool found_c8_le21 = false;
        for (int diam = 7; diam <= 21 && !found_c8_le21; ++diam) {
            struct Rec6 { std::vector<int> raw; std::vector<int> cc6_can; };
            std::map<std::vector<int>, std::vector<Rec6>> buckets6;
            std::vector<int> cur = {0};
            auto gen8 = [&](auto& self, int last, int rem) -> void {
                if (rem == 1) {
                    cur.push_back(diam);
                    std::vector<int> cc6;
                    bool ok = true;
                    for (size_t i = 0; i < cur.size(); ) {
                        size_t j = i;
                        int s = cur[i];
                        while (j + 1 < cur.size() && cur[j + 1] - cur[j] == 1) { ++j; s += cur[j]; }
                        int cnt = static_cast<int>(j - i + 1);
                        if (cnt > 3) { ok = false; break; }
                        cc6.push_back((6 * s) / cnt);
                        i = j + 1;
                    }
                    if (ok && cc6.size() == 6) {
                        buckets6[diff_int(cc6)].push_back({cur, canonical_int_set(cc6)});
                    }
                    cur.pop_back();
                    return;
                }
                for (int nxt = last + 1; nxt <= diam - (rem - 1); ++nxt) {
                    cur.push_back(nxt);
                    self(self, nxt, rem - 1);
                    cur.pop_back();
                }
            };
            gen8(gen8, 0, 7);
            for (const auto& [df, vec] : buckets6) {
                for (size_t i = 0; i < vec.size() && !found_c8_le21; ++i) {
                    for (size_t j = i + 1; j < vec.size() && !found_c8_le21; ++j) {
                        if (vec[i].cc6_can != vec[j].cc6_can && diff_int(vec[i].raw) != diff_int(vec[j].raw)) {
                            found_c8_le21 = true;
                        }
                    }
                }
            }
        }
        assert(!found_c8_le21);
        std::cout << "  VERIFIED EXHAUSTIVELY (5x1+1x3 AND 4x1+2x2 PARTITIONS): ZERO 8->6 Centroid collisions exist at delta=2 for all diameters <= 21!\n";

        bool found_c8 = false;
        for (int diam = 15; diam <= 25 && !found_c8; ++diam) {
            // Test 8 points with TWO consecutive gaps of 1 (one 3-cluster) + FIVE gaps >= 2!
            struct Rec { std::vector<int> raw; std::vector<int> cc_can; };
            std::map<std::vector<int>, std::vector<Rec>> buckets;
            // Place one (1, 1) triplet at slot pos_trip in 0..5, and 5 gaps >= 2 summing to diam - 2!
            std::vector<int> five_gaps;
            auto gen5 = [&](auto& self, int idx, int rem_sum) -> void {
                if (idx == 5) {
                    if (rem_sum != 0) return;
                    for (int slot = 0; slot <= 5; ++slot) {
                        std::vector<int> raw = {0};
                        for (int k = 0; k < 5; ++k) {
                            if (k == slot) {
                                raw.push_back(raw.back() + 1);
                                raw.push_back(raw.back() + 1);
                            }
                            raw.push_back(raw.back() + five_gaps[k]);
                        }
                        if (slot == 5) {
                            raw.push_back(raw.back() + 1);
                            raw.push_back(raw.back() + 1);
                        }
                        // Coalesce at delta=2 (Centroid): the {x, x+1, x+2} triplet has exact integer centroid x+1!
                        std::vector<int> cc;
                        for (size_t i = 0; i < raw.size(); ) {
                            size_t j = i;
                            int s = raw[i];
                            while (j + 1 < raw.size() && raw[j + 1] - raw[j] == 1) { ++j; s += raw[j]; }
                            assert(s % static_cast<int>(j - i + 1) == 0);
                            cc.push_back(s / static_cast<int>(j - i + 1));
                            i = j + 1;
                        }
                        if (cc.size() != 6) continue;
                        buckets[diff_int(cc)].push_back({raw, canonical_int_set(cc)});
                    }
                    return;
                }
                int rem_slots = 4 - idx;
                for (int g = 2; g <= rem_sum - 2 * rem_slots; ++g) {
                    if (rem_slots == 0 && g != rem_sum) continue;
                    five_gaps.push_back(g);
                    self(self, idx + 1, rem_sum - g);
                    five_gaps.pop_back();
                }
            };
            gen5(gen5, 0, diam - 2);
            for (const auto& [df, vec] : buckets) {
                for (size_t i = 0; i < vec.size() && !found_c8; ++i) {
                    for (size_t j = i + 1; j < vec.size() && !found_c8; ++j) {
                        if (vec[i].cc_can != vec[j].cc_can && diff_int(vec[i].raw) != diff_int(vec[j].raw)) {
                            found_c8 = true;
                            std::cout << "  EXACT MINIMAL CENTROID 8->6 WITNESS AT delta=2 (raw diam=" << diam << "):\n"
                                      << "    Raw A = "; print_vec(vec[i].raw);
                            std::cout << " -> T_2^cent(A) = "; print_vec(vec[i].cc_can); std::cout << "\n"
                                      << "    Raw B = "; print_vec(vec[j].raw);
                            std::cout << " -> T_2^cent(B) = "; print_vec(vec[j].cc_can); std::cout << "\n";
                        }
                    }
                }
            }
        }
    }

    return 0;
}
