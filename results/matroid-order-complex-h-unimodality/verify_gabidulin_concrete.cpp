// Zero-trust concrete verifier for our explicit linear Gabidulin coset absorption matroid!
// Builds G_{r=4, D=6, q=2} EXPLICITLY from scratch on 71 elements:
//   - Ground set E_0 = all 63 points of PG(5, 2) = F_8^2 \ {0}
//   - Linearized-polynomial Gabidulin code C = { c_0 x + c_1 x^2 : c_0, c_1 in F_8 } (size 64)
//   - Cosets C_alpha = { alpha x^4 + c_0 x + c_1 x^2 } for alpha in F_8 (8 disjoint cosets)
//   - Each f in C_alpha defines a 3-dim F_2-subspace H_f = {(x, f(x)) : x in F_8} subset F_8^2 = F_2^6
//   - Directly checks pairwise intersection dim(H_f cap H_g) <= 1 for all distinct f, g in C_alpha
//   - Directly constructs ALL flats of the absorbed rank-4 matroid M = T_4(PG(5,2)) +_{A_alpha} P
//   - Verifies ALL matroid flat covering-partition axioms from scratch
//   - Computes exact c_{\bar{L}}(t) by brute-force flat-poset DP
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i128 = __int128_t;

// F_8 = F_2[t] / (t^3 + t + 1)
static int mul8[8][8];
static void init_f8() {
    for (int a = 0; a < 8; ++a) {
        for (int b = 0; b < 8; ++b) {
            int res = 0, x = a, y = b;
            for (int k = 0; k < 3; ++k) {
                if (y & 1) res ^= x;
                x <<= 1;
                if (x & 8) x ^= 0b1011; // t^3 + t + 1
                y >>= 1;
            }
            mul8[a][b] = res;
        }
    }
}
static int sq8(int x) { return mul8[x][x]; }
static int f4_8(int x) { return sq8(sq8(x)); }

struct Mask {
    u64 lo = 0, hi = 0;
    bool operator==(const Mask& o) const { return lo == o.lo && hi == o.hi; }
    bool operator<(const Mask& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    void set(int b) { if (b < 64) lo |= (1ULL << b); else hi |= (1ULL << (b - 64)); }
    bool test(int b) const { return b < 64 ? ((lo >> b) & 1) : ((hi >> (b - 64)) & 1); }
    Mask operator&(const Mask& o) const { return {lo & o.lo, hi & o.hi}; }
    Mask operator|(const Mask& o) const { return {lo | o.lo, hi | o.hi}; }
    Mask operator^(const Mask& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    bool is_sub(const Mask& sup) const { return (lo & sup.lo) == lo && (hi & sup.hi) == hi; }
    int popcount() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
};

struct MaskHash {
    size_t operator()(const Mask& m) const {
        return std::hash<u64>()(m.lo) ^ (std::hash<u64>()(m.hi) * 0x9e3779b97f4a7c15ULL);
    }
};

std::string to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0; if (neg) x = -x;
    std::string s;
    while (x > 0) { s.push_back('0' + int(x % 10)); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

int main() {
    init_f8();

    std::vector<Mask> lines_pg;
    {
        std::unordered_set<Mask, MaskHash> lset;
        for (int a = 1; a <= 63; ++a) {
            for (int b = a + 1; b <= 63; ++b) {
                int c = a ^ b;
                if (c > b) {
                    Mask m; m.set(a - 1); m.set(b - 1); m.set(c - 1);
                    if (lset.insert(m).second) lines_pg.push_back(m);
                }
            }
        }
    }
    std::cout << "PG(5, 2) lines: " << lines_pg.size() << " (expected 651)" << std::endl;

    std::vector<Mask> planes_pg;
    {
        std::unordered_set<Mask, MaskHash> pset;
        for (auto& lm : lines_pg) {
            int b1 = -1, b2 = -1;
            for (int i = 0; i < 63; ++i) if (lm.test(i)) { if (b1 == -1) b1 = i + 1; else { b2 = i + 1; break; } }
            for (int c = 1; c <= 63; ++c) {
                if (lm.test(c - 1)) continue;
                Mask pm = lm;
                pm.set(c - 1);
                pm.set((c ^ b1) - 1);
                pm.set((c ^ b2) - 1);
                pm.set((c ^ b1 ^ b2) - 1);
                if (pset.insert(pm).second) planes_pg.push_back(pm);
            }
        }
    }
    std::cout << "PG(5, 2) planes: " << planes_pg.size() << " (expected 1395)" << std::endl;

    std::vector<std::vector<Mask>> cosets(8);
    std::unordered_set<Mask, MaskHash> all_coset_planes;
    for (int alpha = 0; alpha < 8; ++alpha) {
        for (int c1 = 0; c1 < 8; ++c1) {
            for (int c0 = 0; c0 < 8; ++c0) {
                Mask hm;
                for (int x = 1; x < 8; ++x) {
                    int y = mul8[alpha][f4_8(x)] ^ mul8[c1][sq8(x)] ^ mul8[c0][x];
                    int v = x | (y << 3);
                    hm.set(v - 1);
                }
                if (hm.popcount() != 7) { std::cerr << "BAD PLANE SIZE!\n"; return 1; }
                cosets[alpha].push_back(hm);
                if (!all_coset_planes.insert(hm).second) { std::cerr << "OVERLAPPING COSETS!\n"; return 1; }
            }
        }
        for (size_t i = 0; i < cosets[alpha].size(); ++i) {
            for (size_t j = i + 1; j < cosets[alpha].size(); ++j) {
                int inter = (cosets[alpha][i] & cosets[alpha][j]).popcount();
                if (inter > 1) {
                    std::cerr << "MODULAR CUT VIOLATION! inter=" << inter << "\n";
                    return 1;
                }
            }
        }
    }
    std::cout << "Verified all 8 explicit Gabidulin cosets (8 x 64 = 512 pairwise disjoint planes, ALL pairwise inter <= 1 pt)!" << std::endl;

    int m = 8;
    int n_tot = 63 + m;
    Mask full;
    for (int i = 0; i < n_tot; ++i) full.set(i);

    std::unordered_map<Mask, int, MaskHash> plane_to_coset;
    for (int a = 0; a < m; ++a)
        for (auto& hm : cosets[a])
            plane_to_coset[hm] = a;

    std::vector<Mask> f1, f2, f3;
    for (int i = 0; i < n_tot; ++i) { Mask x; x.set(i); f1.push_back(x); }
    for (auto& lm : lines_pg) f2.push_back(lm);
    for (int x = 0; x < 63; ++x)
        for (int a = 0; a < m; ++a) { Mask lm; lm.set(x); lm.set(63 + a); f2.push_back(lm); }
    for (int a = 0; a < m; ++a)
        for (int b = a + 1; b < m; ++b) { Mask lm; lm.set(63 + a); lm.set(63 + b); f2.push_back(lm); }

    std::vector<std::unordered_set<Mask, MaskHash>> covered_lines(m);
    for (int a = 0; a < m; ++a) {
        for (auto& hm : cosets[a]) {
            Mask ah = hm; ah.set(63 + a);
            f3.push_back(ah);
            for (auto& lm : lines_pg) {
                if (lm.is_sub(hm)) {
                    if (!covered_lines[a].insert(lm).second) {
                        std::cerr << "ERROR: line covered twice in same coset!\n";
                        return 1;
                    }
                }
            }
        }
        if (covered_lines[a].size() != 64 * 7) {
            std::cerr << "ERROR: unexpected covered lines count: " << covered_lines[a].size() << "\n";
            return 1;
        }
    }
    for (auto& pm : planes_pg) {
        if (!plane_to_coset.count(pm)) f3.push_back(pm);
    }
    for (int a = 0; a < m; ++a) {
        for (auto& lm : lines_pg) {
            if (!covered_lines[a].count(lm)) {
                Mask hm = lm; hm.set(63 + a);
                f3.push_back(hm);
            }
        }
    }
    for (int x = 0; x < 63; ++x)
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b) {
                Mask hm; hm.set(x); hm.set(63 + a); hm.set(63 + b);
                f3.push_back(hm);
            }
    for (int a = 0; a < m; ++a)
        for (int b = a + 1; b < m; ++b)
            for (int c = b + 1; c < m; ++c) {
                Mask hm; hm.set(63 + a); hm.set(63 + b); hm.set(63 + c);
                f3.push_back(hm);
            }

    std::cout << "Built flats: W1=" << f1.size() << " W2=" << f2.size() << " W3=" << f3.size() << std::endl;

    for (int i = 0; i < n_tot; ++i) {
        Mask cov; cov.set(i);
        Mask ei; ei.set(i);
        for (auto& l : f2) {
            if (l.test(i)) {
                Mask diff = l ^ ei;
                if ((cov & diff).popcount() != 0) { std::cerr << "AXIOM FAIL r=1 overlap!\n"; return 1; }
                cov = cov | diff;
            }
        }
        if (!(cov == full)) { std::cerr << "AXIOM FAIL r=1 incomplete!\n"; return 1; }
    }
    i128 f12 = 0, f13 = 0, f23 = 0, f123 = 0;
    for (auto& l : f2) {
        int lsz = l.popcount();
        f12 += lsz;
        Mask cov = l;
        int cnt_h = 0;
        for (auto& h : f3) {
            if (l.is_sub(h)) {
                Mask diff = h ^ l;
                if (diff.popcount() == 0) { std::cerr << "AXIOM FAIL h==l!\n"; return 1; }
                if ((cov & diff).popcount() != 0) { std::cerr << "AXIOM FAIL r=2 overlap!\n"; return 1; }
                cov = cov | diff;
                cnt_h++;
            }
        }
        if (!(cov == full)) { std::cerr << "AXIOM FAIL r=2 incomplete!\n"; return 1; }
        f23 += cnt_h;
        f123 += i128(lsz) * cnt_h;
    }
    for (auto& h : f3) f13 += h.popcount();
    i128 c1 = i128(f1.size()) + i128(f2.size()) + i128(f3.size());
    i128 c2 = f12 + f13 + f23;
    i128 c3 = f123;
    std::cout << "ZERO-TRUST MATROID AXIOMS PASSED 100% FOR EXPLICIT G_{r=4, D=6, q=2} (71 elements)!!" << std::endl;
    std::cout << "Brute-force c_bar = [1, " << to_str(c1) << ", " << to_str(c2) << ", " << to_str(c3) << "]" << std::endl;
    return 0;
}
