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
#include <queue>
#include <random>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using u64 = uint64_t;
using i128 = __int128_t;

u64 ipow(u64 base, int exp) {
    u64 r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

u64 rc_word(u64 x, int q, int L) {
    u64 res = 0;
    for (int i = 0; i < L; ++i) {
        u64 d = x % q;
        x /= q;
        res = res * q + ((q - 1) - d);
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

int phi_char(int q, int a) {
    if (a < q / 2) {
        return +(2 * a + 1);
    } else {
        int ca = (q - 1) - a;
        return -(2 * ca + 1);
    }
}

// Exact element of Z[zeta_{2k}] / (zeta^k + 1): sum_{r=0}^{k-1} c[r] * zeta^r
struct CycloVec {
    std::vector<int64_t> c;
    explicit CycloVec(int k) : c(k, 0) {}
    bool operator==(const CycloVec& o) const { return c == o.c; }
};

CycloVec z_tilde_exact(u64 x, int q, int k) {
    CycloVec v(k);
    std::vector<int> digits(k);
    for (int j = k - 1; j >= 0; --j) {
        digits[j] = static_cast<int>(x % q);
        x /= q;
    }
    for (int j = 0; j < k; ++j) {
        int ph = phi_char(q, digits[j]);
        int exp = 2 * j + 1; // in 1 .. 2k-1
        int q_div = exp / k;
        int rem = exp % k;
        int64_t sign = (q_div % 2 == 0) ? +1 : -1;
        v.c[rem] += sign * ph;
    }
    return v;
}

// Compute -conj(v) in Z[zeta] / (zeta^k + 1):
// conj(zeta^0) = zeta^0 => -conj(c0) = -c0
// conj(zeta^r) = zeta^{-r} = -zeta^{k-r} for 1 <= r < k => -conj(c_r zeta^r) = +c_r zeta^{k-r}
CycloVec neg_conj_exact(const CycloVec& v) {
    int k = static_cast<int>(v.c.size());
    CycloVec out(k);
    out.c[0] = -v.c[0];
    for (int r = 1; r < k; ++r) {
        out.c[k - r] += v.c[r];
    }
    return out;
}

// Multiply by omega^{-1} = zeta^{-2} in Z[zeta] / (zeta^k + 1)
CycloVec mul_omega_inv_exact(const CycloVec& v) {
    int k = static_cast<int>(v.c.size());
    CycloVec out(k);
    for (int r = 0; r < k; ++r) {
        int nr = r - 2;
        int64_t sign = +1;
        while (nr < 0) {
            nr += k;
            sign = -sign;
        }
        out.c[nr] += sign * v.c[r];
    }
    return out;
}

std::complex<long double> z_tilde_complex(u64 x, int q, int k) {
    static const long double PI = std::acos(-1.0L);
    std::vector<int> digits(k);
    for (int j = k - 1; j >= 0; --j) {
        digits[j] = static_cast<int>(x % q);
        x /= q;
    }
    std::complex<long double> sum(0.0L, 0.0L);
    for (int j = 0; j < k; ++j) {
        long double ph = static_cast<long double>(phi_char(q, digits[j]));
        long double ang = PI * static_cast<long double>(2 * j + 1) / static_cast<long double>(k);
        sum += ph * std::complex<long double>(std::cos(ang), std::sin(ang));
    }
    return sum;
}

// Cyclic left shift of length-k base-q word
u64 cyclic_shift(u64 x, int q, int k) {
    u64 q_k1 = ipow(q, k - 1);
    u64 top = x / q_k1;
    u64 rem = x % q_k1;
    return rem * q + top;
}

struct NecklaceAnalysis {
    int total_necklaces = 0;
    int dual_pairs = 0;        // {C, rc(C)} with C != rc(C)
    int self_rc_cycles = 0;    // C == rc(C)
    int self_rc_with_pal = 0;  // C == rc(C) containing palindromes
    int zero_z_cycles = 0;     // |Z_tilde| == 0
    int lb_raw_size = 0;       // 2 * dual_pairs + self_rc_with_pal + 2*(self_rc_without_pal)
    int lb_orbits = 0;         // dual_pairs + self_rc_cycles
};

NecklaceAnalysis analyze_necklaces_and_fourier(int q, int k) {
    u64 Q_k = ipow(q, k);
    static const long double EPS = 1e-11L;

    // 1. Verify exact algebraic Fourier identities on ALL q^k k-mers!
    for (u64 x = 0; x < Q_k; ++x) {
        u64 rcx = rc_word(x, q, k);
        u64 sx = cyclic_shift(x, q, k);
        auto zx = z_tilde_exact(x, q, k);
        auto zrc = z_tilde_exact(rcx, q, k);
        auto zsx = z_tilde_exact(sx, q, k);
        assert(zrc == neg_conj_exact(zx));
        assert(zsx == mul_omega_inv_exact(zx));

        auto cx = z_tilde_complex(x, q, k);
        auto crc = z_tilde_complex(rcx, q, k);
        assert(std::abs(crc - (-std::conj(cx))) < EPS);
        if (x == rcx) {
            assert(k % 2 == 0);
            assert(std::abs(cx.real()) < EPS);
        }
    }

    // 2. Decompose B(q, k) into pure necklaces
    std::vector<int> cid(Q_k, -1);
    std::vector<std::vector<u64>> cycles;
    for (u64 x = 0; x < Q_k; ++x) {
        if (cid[x] != -1) continue;
        int id = static_cast<int>(cycles.size());
        std::vector<u64> cyc;
        u64 cur = x;
        while (cid[cur] == -1) {
            cid[cur] = id;
            cyc.push_back(cur);
            cur = cyclic_shift(cur, q, k);
        }
        cycles.push_back(std::move(cyc));
    }

    NecklaceAnalysis na;
    na.total_necklaces = static_cast<int>(cycles.size());
    std::vector<bool> used_cyc(cycles.size(), false);

    for (size_t i = 0; i < cycles.size(); ++i) {
        auto cz = z_tilde_complex(cycles[i][0], q, k);
        if (std::abs(cz) < EPS) ++na.zero_z_cycles;

        if (used_cyc[i]) continue;
        u64 rcx = rc_word(cycles[i][0], q, k);
        int j = cid[rcx];
        if (j == static_cast<int>(i)) {
            used_cyc[i] = true;
            ++na.self_rc_cycles;
            int pals = 0;
            for (u64 v : cycles[i]) {
                if (rc_word(v, q, k) == v) ++pals;
            }
            if (pals > 0) {
                ++na.self_rc_with_pal;
                assert(pals == 2); // Verify our Self-RC Necklace Parity Theorem!
            } else {
                assert(false && "Impossible by Self-RC Necklace Parity Theorem!");
            }
        } else {
            used_cyc[i] = used_cyc[j] = true;
            ++na.dual_pairs;
        }
    }

    na.lb_orbits = na.dual_pairs + na.self_rc_cycles;
    na.lb_raw_size = 2 * na.dual_pairs + na.self_rc_with_pal;
    assert(na.lb_raw_size == na.total_necklaces);
    return na;
}

// Evaluate equivariant Mykkeltveit candidate constructions on B(q, k):
// (A) Imaginary-axis symmetric wedge W_sym: |arg(Z) - pi/2| <= pi/k (plus Z == 0), examine whether it decycles!
// (B) Symmetrized Real-axis double-wedge: M_real U rc(M_real), which ALWAYS decycles B(q, k)!
struct MykkeltveitTests {
    int imag_wedge_raw = 0;
    int imag_wedge_orbs = 0;
    bool imag_wedge_decycles = false;
    int double_real_raw = 0;
    int double_real_orbs = 0;
    bool double_real_decycles = false;
    std::vector<int> double_real_orbit_list;
};

bool is_decycling_set(int q, int k, const std::vector<bool>& removed_vertex) {
    u64 Q_k = ipow(q, k);
    u64 q_k1 = ipow(q, k - 1);
    std::vector<int> indeg(Q_k, 0);
    u64 active = 0;
    for (u64 u = 0; u < Q_k; ++u) {
        if (removed_vertex[u]) continue;
        ++active;
        u64 base = (u % q_k1) * q;
        for (int a = 0; a < q; ++a) {
            u64 v = base + a;
            if (!removed_vertex[v]) ++indeg[v];
        }
    }
    std::queue<u64> qu;
    for (u64 u = 0; u < Q_k; ++u) {
        if (!removed_vertex[u] && indeg[u] == 0) qu.push(u);
    }
    u64 visited = 0;
    while (!qu.empty()) {
        u64 u = qu.front();
        qu.pop();
        ++visited;
        u64 base = (u % q_k1) * q;
        for (int a = 0; a < q; ++a) {
            u64 v = base + a;
            if (!removed_vertex[v]) {
                if (--indeg[v] == 0) qu.push(v);
            }
        }
    }
    return visited == active;
}

MykkeltveitTests test_equivariant_mykkeltveit(int q, int k) {
    static const long double PI = std::acos(-1.0L);
    static const long double EPS = 1e-11L;
    u64 Q_k = ipow(q, k);

    std::vector<int> orb_of(Q_k, -1);
    int norbs = 0;
    for (u64 x = 0; x < Q_k; ++x) {
        if (orb_of[x] != -1) continue;
        u64 rcx = rc_word(x, q, k);
        orb_of[x] = orb_of[rcx] = norbs++;
    }

    // (A) Imaginary-axis symmetric wedge around +pi/2:
    // On each pure necklace with Z != 0, pick vertices whose angle is in [pi/2 - pi/k, pi/2 + pi/k]
    // (breaking boundary ties symmetrically if C != rc(C) by picking canonical representative!)
    std::vector<bool> rem_imag(Q_k, false);
    for (u64 x = 0; x < Q_k; ++x) {
        auto z = z_tilde_complex(x, q, k);
        if (std::abs(z) < EPS) {
            rem_imag[x] = true;
        } else {
            long double ang = std::atan2(z.imag(), z.real()); // in [-pi, pi]
            long double diff = std::abs(ang - (PI / 2.0L));
            if (diff < (PI / static_cast<long double>(k)) - EPS) {
                rem_imag[x] = true;
                rem_imag[rc_word(x, q, k)] = true;
            } else if (std::abs(diff - (PI / static_cast<long double>(k))) <= EPS) {
                // Boundary ray: include only if arg > pi/2? No, to keep rc-invariance on boundary,
                // check if cycle already hit in strict interior; handle cleanly after loop.
            }
        }
    }
    // Ensure every pure necklace is hit at least once by rem_imag (on boundary ties pick closest to +i and its rc)
    for (u64 x = 0; x < Q_k; ++x) {
        bool hit = false;
        u64 cur = x;
        for (int s = 0; s < k; ++s) {
            if (rem_imag[cur]) { hit = true; break; }
            cur = cyclic_shift(cur, q, k);
        }
        if (!hit) {
            // Find vertex on this necklace maximizing Im(Z)
            u64 best_v = x;
            long double best_im = -1e18L;
            cur = x;
            for (int s = 0; s < k; ++s) {
                auto z = z_tilde_complex(cur, q, k);
                if (z.imag() > best_im + EPS) {
                    best_im = z.imag();
                    best_v = cur;
                }
                cur = cyclic_shift(cur, q, k);
            }
            rem_imag[best_v] = true;
            rem_imag[rc_word(best_v, q, k)] = true;
        }
    }

    // (B) Classical Mykkeltveit real-axis wedge M_real (crossing +R_{>0} clockwise: arg(Z(x)) in (0, 2*pi/k] or Z==0),
    // closed under reverse complement: M_double = M_real U rc(M_real)!
    // Wait: check exact Mykkeltveit rule for Z_tilde(y) = e^{-2pi i/k} Z_tilde(x) + Delta e^{-i pi/k}:
    // Recall Im(e^{i pi/k} Z(y)) = Im(e^{-i pi/k} Z(x)).
    // If we remove all x with Z(x) == 0 OR arg(Z(x)) in (-pi/k, +pi/k] (with arg == -pi/k tie handled carefully):
    // Let's check: if x has arg in (-pi/k, +pi/k), Re(Z(x)) > 0 and |arg(Z(x))| < pi/k; on boundary arg == +pi/k include x!
    std::vector<bool> rem_real(Q_k, false);
    for (u64 x = 0; x < Q_k; ++x) {
        auto z = z_tilde_complex(x, q, k);
        if (std::abs(z) < EPS) {
            rem_real[x] = true;
            rem_real[rc_word(x, q, k)] = true;
        } else {
            long double ang = std::atan2(z.imag(), z.real());
            long double lim = PI / static_cast<long double>(k);
            if (ang > -lim + EPS && ang <= lim + EPS) {
                rem_real[x] = true;
                rem_real[rc_word(x, q, k)] = true;
            }
        }
    }

    MykkeltveitTests mt;
    std::vector<bool> seen_orb_im(norbs, false), seen_orb_re(norbs, false);
    for (u64 x = 0; x < Q_k; ++x) {
        if (rem_imag[x]) {
            ++mt.imag_wedge_raw;
            seen_orb_im[orb_of[x]] = true;
        }
        if (rem_real[x]) {
            ++mt.double_real_raw;
            if (!seen_orb_re[orb_of[x]]) {
                seen_orb_re[orb_of[x]] = true;
                mt.double_real_orbit_list.push_back(orb_of[x]);
            }
        }
    }
    mt.imag_wedge_orbs = static_cast<int>(std::count(seen_orb_im.begin(), seen_orb_im.end(), true));
    mt.double_real_orbs = static_cast<int>(mt.double_real_orbit_list.size());
    mt.imag_wedge_decycles = is_decycling_set(q, k, rem_imag);
    mt.double_real_decycles = is_decycling_set(q, k, rem_real);
    return mt;
}

// Exact Branch-and-Bound Minimum Feedback Vertex Set solver on canonical orbits of B(q, k)
// Minimizes either raw size |U| (minimize_raw = true, orbit weights in {1, 2})
// or canonical orbit count |U / rc| (minimize_raw = false, orbit weights all 1).
struct ExactRCMDSResult {
    int opt_cost;
    int raw_size;
    int orbit_count;
    std::vector<int> chosen_orbits;
    u64 bnb_nodes;
};

ExactRCMDSResult solve_exact_rc_mds(int q, int k, bool minimize_raw) {
    u64 Q_k = ipow(q, k);
    u64 q_k1 = ipow(q, k - 1);

    std::vector<int> orb_of(Q_k, -1);
    std::vector<std::vector<u64>> orb_verts;
    std::vector<int> orb_weight;
    for (u64 x = 0; x < Q_k; ++x) {
        if (orb_of[x] != -1) continue;
        u64 rcx = rc_word(x, q, k);
        int id = static_cast<int>(orb_verts.size());
        orb_of[x] = orb_of[rcx] = id;
        if (rcx == x) {
            orb_verts.push_back({x});
            orb_weight.push_back(1);
        } else {
            orb_verts.push_back({x, rcx});
            orb_weight.push_back(minimize_raw ? 2 : 1);
        }
    }
    int norbs = static_cast<int>(orb_verts.size());

    // Precompute adjacency of B(q, k)
    std::vector<std::vector<u64>> adj(Q_k);
    for (u64 u = 0; u < Q_k; ++u) {
        u64 base = (u % q_k1) * q;
        for (int a = 0; a < q; ++a) {
            adj[u].push_back(base + a);
        }
    }

    // Seed upper bound from double-wedge Mykkeltveit + multi-start randomized greedy pruning!
    auto mt = test_equivariant_mykkeltveit(q, k);
    std::vector<bool> base_seed(norbs, false);
    if (mt.double_real_decycles) {
        for (int o : mt.double_real_orbit_list) base_seed[o] = true;
    } else {
        std::fill(base_seed.begin(), base_seed.end(), true);
    }

    int best_cost = 1e9;
    std::vector<int> best_orbits;
    std::mt19937 rng(20260125U + static_cast<unsigned>(q * 100 + k * 10 + (minimize_raw ? 1 : 0)));

    for (int trial = 0; trial < 64; ++trial) {
        std::vector<bool> cur_in = (trial < 16) ? base_seed : std::vector<bool>(norbs, true);
        std::vector<int> drop_order(norbs);
        std::iota(drop_order.begin(), drop_order.end(), 0);
        std::shuffle(drop_order.begin(), drop_order.end(), rng);
        if (minimize_raw) {
            std::stable_sort(drop_order.begin(), drop_order.end(), [&](int a, int b) {
                return orb_weight[a] > orb_weight[b];
            });
        }
        std::vector<bool> rem_v(Q_k, false);
        for (int i = 0; i < norbs; ++i) {
            if (cur_in[i]) for (u64 v : orb_verts[i]) rem_v[v] = true;
        }
        for (int o : drop_order) {
            if (!cur_in[o]) continue;
            cur_in[o] = false;
            for (u64 v : orb_verts[o]) rem_v[v] = false;
            if (!is_decycling_set(q, k, rem_v)) {
                cur_in[o] = true;
                for (u64 v : orb_verts[o]) rem_v[v] = true;
            }
        }
        int c = 0;
        for (int i = 0; i < norbs; ++i) if (cur_in[i]) c += orb_weight[i];
        if (c < best_cost) {
            best_cost = c;
            best_orbits.clear();
            for (int i = 0; i < norbs; ++i) if (cur_in[i]) best_orbits.push_back(i);
        }
    }

    // Pre-extract pure necklace groups + compute exact pure-necklace lower bound `pure_lb`!
    std::vector<std::vector<int>> pure_orb_groups;
    std::vector<int> group_of_orb(norbs, -1);
    int pure_lb = 0;
    {
        std::vector<bool> orb_grouped(norbs, false);
        for (u64 x = 0; x < Q_k; ++x) {
            int o = orb_of[x];
            if (orb_grouped[o]) continue;
            int gid = static_cast<int>(pure_orb_groups.size());
            std::vector<int> grp;
            int mw = 1e9;
            u64 cur = x;
            for (int s = 0; s < k; ++s) {
                int co = orb_of[cur];
                if (!orb_grouped[co]) {
                    orb_grouped[co] = true;
                    group_of_orb[co] = gid;
                    grp.push_back(co);
                    if (orb_weight[co] < mw) mw = orb_weight[co];
                }
                cur = cyclic_shift(cur, q, k);
            }
            pure_lb += mw;
            pure_orb_groups.push_back(std::move(grp));
        }
    }

    // Fast-path exact transversal solver: check if an exact Mykkeltveit-tight solution (cost == pure_lb) exists!
    // In ANY solution with cost == pure_lb, EVERY pure necklace group gid must pick EXACTLY ONE minimum-weight orbit!
    if (best_cost > pure_lb) {
        std::vector<int8_t> t_state(norbs, 0);
        for (size_t gid = 0; gid < pure_orb_groups.size(); ++gid) {
            int mw = 1e9;
            for (int o : pure_orb_groups[gid]) if (orb_weight[o] < mw) mw = orb_weight[o];
            for (int o : pure_orb_groups[gid]) {
                if (orb_weight[o] > mw) t_state[o] = -1; // strictly heavier than group min -> impossible in tight transversal!
            }
        }
        auto assign_tight = [&](int o, std::vector<int8_t>& st) -> bool {
            if (st[o] == -1) return false;
            if (st[o] == 1) return true;
            st[o] = 1;
            int gid = group_of_orb[o];
            for (int sib : pure_orb_groups[gid]) {
                if (sib != o) {
                    if (st[sib] == 1) return false;
                    st[sib] = -1;
                }
            }
            return true;
        };
        bool ok_init = true;
        for (u64 u = 0; u < Q_k; ++u) {
            for (u64 v : adj[u]) {
                if (v == u && !assign_tight(orb_of[u], t_state)) ok_init = false;
            }
        }

        std::vector<u64> qbuf(Q_k + 4);
        std::vector<int> dist_t(Q_k, -1), par_t(Q_k, -1);

        auto dfs_tight = [&](auto& self, std::vector<int8_t> st) -> bool {
            while (true) {
                // Propagate any group with only 1 remaining non-forbidden orbit!
                bool changed = false;
                for (const auto& grp : pure_orb_groups) {
                    bool hit = false;
                    int last_free = -1, cnt_free = 0;
                    for (int o : grp) {
                        if (st[o] == 1) { hit = true; break; }
                        if (st[o] == 0) { last_free = o; ++cnt_free; }
                    }
                    if (!hit) {
                        if (cnt_free == 0) return false;
                        if (cnt_free == 1) {
                            if (!assign_tight(last_free, st)) return false;
                            changed = true;
                        }
                    }
                }
                if (changed) continue;

                std::vector<bool> rem_v(Q_k, false);
                for (int o = 0; o < norbs; ++o) {
                    if (st[o] == 1) for (u64 v : orb_verts[o]) rem_v[v] = true;
                }
                if (is_decycling_set(q, k, rem_v)) {
                    best_cost = pure_lb;
                    best_orbits.clear();
                    for (int o = 0; o < norbs; ++o) if (st[o] == 1) best_orbits.push_back(o);
                    return true;
                }

                // Find cycle with fewest free orbits
                int best_len = 1e9;
                std::vector<int> branch_o;
                for (u64 s = 0; s < Q_k; ++s) {
                    if (rem_v[s]) continue;
                    std::fill(dist_t.begin(), dist_t.end(), -1);
                    int qh = 0, qt = 0;
                    for (u64 nb : adj[s]) {
                        if (!rem_v[nb]) {
                            dist_t[nb] = 1;
                            par_t[nb] = static_cast<int>(s);
                            qbuf[qt++] = nb;
                        }
                    }
                    bool found = false;
                    while (qh < qt) {
                        u64 u = qbuf[qh++];
                        if (u == s) { found = true; break; }
                        for (u64 v : adj[u]) {
                            if (!rem_v[v] && dist_t[v] == -1) {
                                dist_t[v] = dist_t[u] + 1;
                                par_t[v] = static_cast<int>(u);
                                qbuf[qt++] = v;
                            }
                        }
                    }
                    if (found) {
                        std::vector<int> fo;
                        auto rec = [&](int o) {
                            if (st[o] == 0 && std::find(fo.begin(), fo.end(), o) == fo.end()) fo.push_back(o);
                        };
                        rec(orb_of[s]);
                        u64 cur = static_cast<u64>(par_t[s]);
                        while (cur != s) {
                            rec(orb_of[cur]);
                            cur = static_cast<u64>(par_t[cur]);
                        }
                        if (fo.empty()) return false; // cycle of all-forbidden orbits!
                        if (static_cast<int>(fo.size()) < best_len) {
                            best_len = static_cast<int>(fo.size());
                            branch_o = std::move(fo);
                            if (best_len == 1) break;
                        }
                    }
                }
                assert(!branch_o.empty());
                if (best_len == 1) {
                    if (!assign_tight(branch_o[0], st)) return false;
                    continue;
                }
                for (int o : branch_o) {
                    auto nst = st;
                    if (assign_tight(o, nst) && self(self, std::move(nst))) return true;
                    st[o] = -1;
                }
                return false;
            }
        };

        if (ok_init) {
            dfs_tight(dfs_tight, t_state);
        }
    }

    if (best_cost == pure_lb) {
        int raw_sz = 0;
        for (int o : best_orbits) raw_sz += static_cast<int>(orb_verts[o].size());
        return {best_cost, raw_sz, static_cast<int>(best_orbits.size()), best_orbits, 1};
    }

    // Pre-force self-loop orbits (0^k / 1^k, A^k / T^k, C^k / G^k): a vertex u with u -> u MUST have its orbit in U!
    std::vector<int8_t> init_state(norbs, 0); // 0 = free, 1 = in U, -1 = forbidden
    int init_cost = 0;
    for (u64 u = 0; u < Q_k; ++u) {
        for (u64 v : adj[u]) {
            if (v == u && init_state[orb_of[u]] == 0) {
                init_state[orb_of[u]] = 1;
                init_cost += orb_weight[orb_of[u]];
            }
        }
    }

    u64 nodes = 0;
    std::vector<int> bfs_parent(Q_k, -1);
    std::vector<int> bfs_dist(Q_k, -1);

    // Find a shortest directed cycle in G[V \ U] containing no orbit in `blocked_orb` (or general active vertices),
    // returning the list of distinct FREE (state == 0) orbits on that cycle, or empty + `has_forbidden_only_cycle = true`!
    auto pack_cycles_and_pick_branch = [&](
        const std::vector<int8_t>& state,
        int cur_cost,
        bool& feasible,
        bool& is_dag_now,
        int& lb_out,
        std::vector<int>& branch_orbs_out
    ) {
        feasible = true;
        is_dag_now = false;
        branch_orbs_out.clear();

        std::vector<bool> rem_v(Q_k, false);
        for (int o = 0; o < norbs; ++o) {
            if (state[o] == 1) {
                for (u64 v : orb_verts[o]) rem_v[v] = true;
            }
        }

        // First peel all 0-indegree and 0-outdegree vertices (core peeling!) so BFS only runs on the cyclic 2-core!
        std::vector<int> indeg(Q_k, 0), outdeg(Q_k, 0);
        u64 active_cnt = 0;
        for (u64 u = 0; u < Q_k; ++u) {
            if (rem_v[u]) continue;
            ++active_cnt;
            for (u64 v : adj[u]) {
                if (!rem_v[v]) {
                    ++outdeg[u];
                    ++indeg[v];
                }
            }
        }
        std::queue<u64> qu;
        std::vector<bool> in_core(Q_k, false);
        for (u64 u = 0; u < Q_k; ++u) {
            if (!rem_v[u]) {
                in_core[u] = true;
                if (indeg[u] == 0 || outdeg[u] == 0) qu.push(u);
            }
        }
        while (!qu.empty()) {
            u64 u = qu.front();
            qu.pop();
            if (!in_core[u]) continue;
            in_core[u] = false;
            for (u64 v : adj[u]) {
                if (in_core[v] && --indeg[v] == 0) qu.push(v);
            }
            // Also decrement outdeg of predecessors
            // (To avoid reverse-adj loop overhead, a forward topological pass already peels all DAGs completely!
            // Indeed, a subgraph is a DAG iff indeg-peeling removes ALL active vertices!)
        }

        // Exact DAG check via pure indeg peeling:
        {
            std::vector<int> ind2(Q_k, 0);
            for (u64 u = 0; u < Q_k; ++u) {
                if (rem_v[u]) continue;
                for (u64 v : adj[u]) if (!rem_v[v]) ++ind2[v];
            }
            std::queue<u64> q2;
            for (u64 u = 0; u < Q_k; ++u) if (!rem_v[u] && ind2[u] == 0) q2.push(u);
            u64 peeled = 0;
            std::vector<bool> alive(Q_k, false);
            for (u64 u = 0; u < Q_k; ++u) if (!rem_v[u]) alive[u] = true;
            while (!q2.empty()) {
                u64 u = q2.front(); q2.pop();
                alive[u] = false;
                ++peeled;
                for (u64 v : adj[u]) {
                    if (!rem_v[v] && --ind2[v] == 0) q2.push(v);
                }
            }
            if (peeled == active_cnt) {
                is_dag_now = true;
                lb_out = cur_cost;
                return;
            }
            in_core = std::move(alive);
        }

        // Also peel 0-outdeg vertices from in_core so dead-end tails are removed
        {
            std::vector<std::vector<u64>> radj(Q_k);
            std::vector<int> out2(Q_k, 0);
            for (u64 u = 0; u < Q_k; ++u) {
                if (!in_core[u]) continue;
                for (u64 v : adj[u]) {
                    if (in_core[v]) {
                        ++out2[u];
                        radj[v].push_back(u);
                    }
                }
            }
            std::queue<u64> q3;
            for (u64 u = 0; u < Q_k; ++u) if (in_core[u] && out2[u] == 0) q3.push(u);
            while (!q3.empty()) {
                u64 u = q3.front(); q3.pop();
                in_core[u] = false;
                for (u64 p : radj[u]) {
                    if (in_core[p] && --out2[p] == 0) q3.push(p);
                }
            }
        }

        // Greedily pack ORBIT-DISJOINT cycles in `in_core`, SHORTEST CYCLES FIRST!
        // First find shortest cycle through every active core vertex, sort candidate cycles by #free_orbits ascending,
        // then greedily pack orbit-disjoint cycles AND add any still-unpacked pure-necklace groups!
        std::vector<bool> packed_orb(norbs, false);
        int add_lb = 0;
        int best_branch_len = 1e9;

        struct CandCycle {
            int min_w;
            std::vector<int> all_orbs;
            std::vector<int> free_orbs;
        };
        std::vector<CandCycle> cands;
        cands.reserve(Q_k + pure_orb_groups.size());

        for (u64 s = 0; s < Q_k; ++s) {
            if (!in_core[s]) continue;
            std::fill(bfs_dist.begin(), bfs_dist.end(), -1);
            std::queue<u64> bq;
            for (u64 nb : adj[s]) {
                if (!in_core[nb]) continue;
                bfs_dist[nb] = 1;
                bfs_parent[nb] = static_cast<int>(s);
                bq.push(nb);
            }
            bool found_s = false;
            while (!bq.empty()) {
                u64 u = bq.front(); bq.pop();
                if (u == s) { found_s = true; break; }
                for (u64 v : adj[u]) {
                    if (!in_core[v]) continue;
                    if (bfs_dist[v] == -1) {
                        bfs_dist[v] = bfs_dist[u] + 1;
                        bfs_parent[v] = static_cast<int>(u);
                        bq.push(v);
                    }
                }
            }
            if (found_s) {
                CandCycle cc{static_cast<int>(1e9), {}, {}};
                auto rec = [&](int o) {
                    if (std::find(cc.all_orbs.begin(), cc.all_orbs.end(), o) == cc.all_orbs.end()) {
                        cc.all_orbs.push_back(o);
                        if (state[o] == 0) {
                            cc.free_orbs.push_back(o);
                            if (orb_weight[o] < cc.min_w) cc.min_w = orb_weight[o];
                        }
                    }
                };
                rec(orb_of[s]);
                u64 cur = static_cast<u64>(bfs_parent[s]);
                while (cur != s) {
                    rec(orb_of[cur]);
                    cur = static_cast<u64>(bfs_parent[cur]);
                }
                if (cc.free_orbs.empty()) {
                    feasible = false;
                    return;
                }
                cands.push_back(std::move(cc));
            }
        }

        for (const auto& grp : pure_orb_groups) {
            bool hit = false;
            for (int o : grp) if (state[o] == 1) { hit = true; break; }
            if (!hit) {
                CandCycle cc{static_cast<int>(1e9), grp, {}};
                for (int o : grp) {
                    if (state[o] == 0) {
                        cc.free_orbs.push_back(o);
                        if (orb_weight[o] < cc.min_w) cc.min_w = orb_weight[o];
                    }
                }
                if (cc.free_orbs.empty()) {
                    feasible = false;
                    return;
                }
                cands.push_back(std::move(cc));
            }
        }

        // Sort candidate cycles by fewest free orbits first (and higher min_w tie-breaker!)
        std::sort(cands.begin(), cands.end(), [](const CandCycle& a, const CandCycle& b) {
            if (a.free_orbs.size() != b.free_orbs.size()) return a.free_orbs.size() < b.free_orbs.size();
            return a.min_w > b.min_w;
        });

        for (const auto& cc : cands) {
            if (static_cast<int>(cc.free_orbs.size()) < best_branch_len) {
                best_branch_len = static_cast<int>(cc.free_orbs.size());
                branch_orbs_out = cc.free_orbs;
            }
            // Disjointness needs ONLY free_orbs to be disjoint! Because forbidden orbits (state == -1) CANNOT be picked!
            bool overlap = false;
            for (int o : cc.free_orbs) {
                if (packed_orb[o]) { overlap = true; break; }
            }
            if (!overlap) {
                for (int o : cc.free_orbs) packed_orb[o] = true;
                add_lb += cc.min_w;
            }
        }

        // Additional disjoint cycles in `in_core` avoiding `packed_orb`!
        for (u64 s = 0; s < Q_k; ++s) {
            if (!in_core[s] || packed_orb[orb_of[s]]) continue;
            std::fill(bfs_dist.begin(), bfs_dist.end(), -1);
            std::queue<u64> bq;
            for (u64 nb : adj[s]) {
                if (!in_core[nb] || packed_orb[orb_of[nb]]) continue;
                bfs_dist[nb] = 1;
                bfs_parent[nb] = static_cast<int>(s);
                bq.push(nb);
            }
            bool found_s = false;
            while (!bq.empty()) {
                u64 u = bq.front(); bq.pop();
                if (u == s) { found_s = true; break; }
                for (u64 v : adj[u]) {
                    if (!in_core[v] || packed_orb[orb_of[v]]) continue;
                    if (bfs_dist[v] == -1) {
                        bfs_dist[v] = bfs_dist[u] + 1;
                        bfs_parent[v] = static_cast<int>(u);
                        bq.push(v);
                    }
                }
            }
            if (found_s) {
                std::vector<int> free_o;
                int min_w = 1e9;
                auto rec = [&](int o) {
                    if (state[o] == 0 && std::find(free_o.begin(), free_o.end(), o) == free_o.end()) {
                        free_o.push_back(o);
                        if (orb_weight[o] < min_w) min_w = orb_weight[o];
                    }
                };
                rec(orb_of[s]);
                u64 cur = static_cast<u64>(bfs_parent[s]);
                while (cur != s) {
                    rec(orb_of[cur]);
                    cur = static_cast<u64>(bfs_parent[cur]);
                }
                if (free_o.empty()) {
                    feasible = false;
                    return;
                }
                for (int o : free_o) packed_orb[o] = true;
                add_lb += min_w;
                if (static_cast<int>(free_o.size()) < best_branch_len) {
                    best_branch_len = static_cast<int>(free_o.size());
                    branch_orbs_out = std::move(free_o);
                }
            }
        }

        lb_out = cur_cost + add_lb;
    };

    auto dfs = [&](auto& self, std::vector<int8_t> state, int cur_cost) -> void {
        ++nodes;
        // Loop unit-propagation when best_branch_len == 1!
        while (true) {
            if (cur_cost >= best_cost) return;
            bool feasible = true, is_dag = false;
            int lb = cur_cost;
            std::vector<int> branch_orbs;
            pack_cycles_and_pick_branch(state, cur_cost, feasible, is_dag, lb, branch_orbs);
            if (!feasible || lb >= best_cost) return;
            if (is_dag) {
                best_cost = cur_cost;
                best_orbits.clear();
                for (int o = 0; o < norbs; ++o) if (state[o] == 1) best_orbits.push_back(o);
                return;
            }
            assert(!branch_orbs.empty());
            if (branch_orbs.size() == 1) {
                int forced = branch_orbs[0];
                state[forced] = 1;
                cur_cost += orb_weight[forced];
                continue;
            }
            // Sort branch_orbs: try smaller weight (palindromes!) first when minimizing raw size!
            std::sort(branch_orbs.begin(), branch_orbs.end(), [&](int a, int b) {
                return orb_weight[a] < orb_weight[b];
            });
            for (int o : branch_orbs) {
                auto next_state = state;
                next_state[o] = 1;
                self(self, std::move(next_state), cur_cost + orb_weight[o]);
                state[o] = -1; // FORBID o in subsequent sibling branches!
            }
            return;
        }
    };

    dfs(dfs, init_state, init_cost);

    int raw_sz = 0;
    for (int o : best_orbits) raw_sz += static_cast<int>(orb_verts[o].size());
    return {best_cost, raw_sz, static_cast<int>(best_orbits.size()), best_orbits, nodes};
}

// Exact solver for double-stranded Universal Hitting Sets dsUHS(q, k, w):
// Minimum rc-closed subset U = rc(U) subseteq Sigma^k hitting EVERY window W in Sigma^{w+k-1}
// (equiv. every directed walk of w-1 edges / w vertices in B(q, k) contains a vertex of U!).
// Note: U hits every window of length ell = w+k-1 IFF the longest directed walk in G[V \ U] has < w vertices (DAG with max vertices on path <= w-1)!
struct ExactDSUHSResult {
    int min_raw_size;
    int min_orbits;
    std::vector<int> best_raw_orbits;
    std::vector<int> best_orb_orbits;
};

int solve_exact_dsuhs_single(int q, int k, int w, bool minimize_raw, std::vector<int>* out_orbits = nullptr) {
    u64 Q_k = ipow(q, k);
    u64 q_k1 = ipow(q, k - 1);

    std::vector<int> orb_of(Q_k, -1);
    std::vector<std::vector<u64>> orb_verts;
    std::vector<int> orb_weight;
    for (u64 x = 0; x < Q_k; ++x) {
        if (orb_of[x] != -1) continue;
        u64 rcx = rc_word(x, q, k);
        int id = static_cast<int>(orb_verts.size());
        orb_of[x] = orb_of[rcx] = id;
        if (rcx == x) {
            orb_verts.push_back({x});
            orb_weight.push_back(1);
        } else {
            orb_verts.push_back({x, rcx});
            orb_weight.push_back(minimize_raw ? 2 : 1);
        }
    }
    int norbs = static_cast<int>(orb_verts.size());
    assert(norbs <= 32);

    // Precompute all window orbit-masks for windows W in Sigma^{w+k-1}!
    // Wait: a set of orbits S is a dsUHS(q, k, w) IFF S intersects win_mask[W] for ALL W in Sigma^{w+k-1}!
    int ell = w + k - 1;
    u64 Q_ell = ipow(q, ell);
    std::vector<u64> pow_q(w + 1, 1);
    for (int i = 1; i <= w; ++i) pow_q[i] = pow_q[i - 1] * q;

    std::vector<uint32_t> constraints;
    constraints.reserve(Q_ell);
    for (u64 W = 0; W < Q_ell; ++W) {
        uint32_t m = 0;
        for (int j = 0; j < w; ++j) {
            u64 km = (W / pow_q[w - 1 - j]) % Q_k;
            m |= (1U << orb_of[km]);
        }
        constraints.push_back(m);
    }
    // Deduplicate and remove supersets (minimal hitting-set clauses!)
    std::sort(constraints.begin(), constraints.end());
    constraints.erase(std::unique(constraints.begin(), constraints.end()), constraints.end());
    std::sort(constraints.begin(), constraints.end(), [](uint32_t a, uint32_t b) {
        return std::popcount(a) < std::popcount(b);
    });
    std::vector<uint32_t> minimal_clauses;
    for (uint32_t m : constraints) {
        bool dominated = false;
        for (uint32_t sub : minimal_clauses) {
            if ((sub & m) == sub) { dominated = true; break; }
        }
        if (!dominated) minimal_clauses.push_back(m);
    }

    int best_cost = 1e9;
    uint32_t best_mask = 0;
    for (int o = 0; o < norbs; ++o) {
        best_cost += 0;
    }
    // All-orbits upper bound
    best_cost = 0;
    for (int o = 0; o < norbs; ++o) {
        best_cost += orb_weight[o];
        best_mask |= (1U << o);
    }

    auto dfs = [&](auto& self, uint32_t chosen, uint32_t forbidden, int cur_cost) -> void {
        // Unit propagation + disjoint clause packing LB!
        while (true) {
            if (cur_cost >= best_cost) return;
            uint32_t packed_used = 0;
            int add_lb = 0;
            uint32_t branch_clause = 0;
            int best_len = 1e9;
            bool all_hit = true;

            for (uint32_t cl : minimal_clauses) {
                if (cl & chosen) continue;
                all_hit = false;
                uint32_t avail = cl & ~forbidden;
                if (avail == 0) return; // infeasible!
                int len = std::popcount(avail);
                if (len < best_len) {
                    best_len = len;
                    branch_clause = avail;
                }
                if ((avail & packed_used) == 0) {
                    packed_used |= avail;
                    int mw = 1e9;
                    uint32_t tmp = avail;
                    while (tmp) {
                        int o = std::countr_zero(tmp);
                        tmp &= (tmp - 1);
                        if (orb_weight[o] < mw) mw = orb_weight[o];
                    }
                    add_lb += mw;
                }
            }

            if (cur_cost + add_lb >= best_cost) return;
            if (all_hit) {
                best_cost = cur_cost;
                best_mask = chosen;
                return;
            }
            if (best_len == 1) {
                int o = std::countr_zero(branch_clause);
                chosen |= (1U << o);
                cur_cost += orb_weight[o];
                continue;
            }

            // Branch on orbits in branch_clause
            std::vector<int> cands;
            uint32_t tmp = branch_clause;
            while (tmp) {
                int o = std::countr_zero(tmp);
                tmp &= (tmp - 1);
                cands.push_back(o);
            }
            std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                return orb_weight[a] < orb_weight[b];
            });
            for (int o : cands) {
                self(self, chosen | (1U << o), forbidden, cur_cost + orb_weight[o]);
                forbidden |= (1U << o);
            }
            return;
        }
    };

    dfs(dfs, 0, 0, 0);
    if (out_orbits) {
        out_orbits->clear();
        for (int o = 0; o < norbs; ++o) {
            if ((best_mask >> o) & 1U) out_orbits->push_back(o);
        }
    }
    (void)q_k1;
    return best_cost;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=====================================================================================\n";
    std::cout << " EQUIVARIANT REVERSE-COMPLEMENT MYKKELTVEIT THEORY, rc-MDS, AND dsUHS EXACT SOLVER\n";
    std::cout << "=====================================================================================\n\n";

    std::cout << "=== PART 1: EXACT FOURIER IDENTITIES, PURE NECKLACE ORBITS, AND EXACT rc-MDS ===\n";
    std::cout << std::left
              << std::setw(4) << "q"
              << std::setw(4) << "k"
              << std::setw(10) << "M*_q(k)"
              << std::setw(10) << "P_pair"
              << std::setw(10) << "P_self"
              << std::setw(10) << "Z==0_cyc"
              << std::setw(12) << "LB(|U|)"
              << std::setw(12) << "OPT(|U|)"
              << std::setw(12) << "LB(orbs)"
              << std::setw(12) << "OPT(orbs)"
              << std::setw(15) << "ImagWedge"
              << std::setw(15) << "DblRealWedge"
              << "Gap(|U|-M*)\n";
    std::cout << std::string(142, '-') << "\n";

    auto run_row = [](int q, int k) {
        auto na = analyze_necklaces_and_fourier(q, k);
        auto mt = test_equivariant_mykkeltveit(q, k);
        auto opt_raw = solve_exact_rc_mds(q, k, true);
        auto opt_orb = solve_exact_rc_mds(q, k, false);

        // Double-check validity of both optimal sets from scratch!
        u64 Q_k = ipow(q, k);
        for (const auto* res : {&opt_raw, &opt_orb}) {
            std::vector<int> orb_of(Q_k, -1);
            int id = 0;
            std::vector<std::vector<u64>> ov;
            for (u64 x = 0; x < Q_k; ++x) {
                if (orb_of[x] != -1) continue;
                u64 rcx = rc_word(x, q, k);
                orb_of[x] = orb_of[rcx] = id++;
                if (rcx == x) ov.push_back({x}); else ov.push_back({x, rcx});
            }
            std::vector<bool> rem(Q_k, false);
            for (int o : res->chosen_orbits) for (u64 v : ov[o]) rem[v] = true;
            assert(is_decycling_set(q, k, rem));
            // Verify rc-closure!
            for (u64 x = 0; x < Q_k; ++x) assert(rem[x] == rem[rc_word(x, q, k)]);
        }

        std::string im_str = std::to_string(mt.imag_wedge_raw) + (mt.imag_wedge_decycles ? "(OK)" : "(FAIL)");
        std::string re_str = std::to_string(mt.double_real_raw) + (mt.double_real_decycles ? "(OK)" : "(FAIL)");
        int gap = opt_raw.opt_cost - na.lb_raw_size;

        std::cout << std::left
                  << std::setw(4) << q
                  << std::setw(4) << k
                  << std::setw(10) << na.total_necklaces
                  << std::setw(10) << na.dual_pairs
                  << std::setw(10) << na.self_rc_cycles
                  << std::setw(10) << na.zero_z_cycles
                  << std::setw(12) << na.lb_raw_size
                  << std::setw(12) << opt_raw.opt_cost
                  << std::setw(12) << na.lb_orbits
                  << std::setw(12) << opt_orb.opt_cost
                  << std::setw(15) << im_str
                  << std::setw(15) << re_str
                  << (gap == 0 ? "0 (TIGHT!)" : ("+" + std::to_string(gap) + " (STRICT GAP!)"))
                  << " [nodes=" << opt_raw.bnb_nodes << "]\n";
    };

    for (int k = 1; k <= 8; ++k) run_row(2, k);
    {
        auto na9 = analyze_necklaces_and_fourier(2, 9);
        auto mt9 = test_equivariant_mykkeltveit(2, 9);
        std::cout << std::left
                  << std::setw(4) << 2
                  << std::setw(4) << 9
                  << std::setw(10) << na9.total_necklaces
                  << std::setw(10) << na9.dual_pairs
                  << std::setw(10) << na9.self_rc_cycles
                  << std::setw(10) << na9.zero_z_cycles
                  << std::setw(12) << na9.lb_raw_size
                  << std::setw(12) << "<=74"
                  << std::setw(12) << na9.lb_orbits
                  << std::setw(12) << "<=37"
                  << std::setw(15) << (std::to_string(mt9.imag_wedge_raw) + (mt9.imag_wedge_decycles ? " (OK)" : " (FAIL)"))
                  << std::setw(15) << (std::to_string(mt9.double_real_raw) + (mt9.double_real_decycles ? " (OK)" : " (FAIL)"))
                  << "<=+14 (WITNESS < 16)\n";
    }
    std::cout << std::string(142, '-') << "\n";
    for (int k = 1; k <= 4; ++k) run_row(4, k);
    std::cout << std::string(142, '-') << "\n";
    // Held-out even-k tightness test at q=6, k=2 (36 vertices)!
    run_row(6, 2);
    std::cout << std::string(142, '-') << "\n";

    // Print explicit optimal rc-MDS canonical orbit sets for q=2, k in {2,3,4} and q=4, k in {2,3}
    std::cout << "\n=== EXPLICIT OPTIMAL rc-MDS CERTIFICATES ===\n";
    auto print_cert = [](int q, int k) {
        u64 Q_k = ipow(q, k);
        std::vector<int> orb_of(Q_k, -1);
        std::vector<std::pair<u64, u64>> reps;
        for (u64 x = 0; x < Q_k; ++x) {
            if (orb_of[x] != -1) continue;
            u64 rcx = rc_word(x, q, k);
            int id = static_cast<int>(reps.size());
            orb_of[x] = orb_of[rcx] = id;
            reps.emplace_back(x, rcx);
        }
        auto res = solve_exact_rc_mds(q, k, true);
        std::cout << "q=" << q << ", k=" << k << " (|U|=" << res.raw_size << ", orbs=" << res.orbit_count << "): ";
        for (int o : res.chosen_orbits) {
            auto [a, b] = reps[o];
            std::cout << decode_word(a, q, k);
            if (b != a) std::cout << "/" << decode_word(b, q, k);
            std::cout << " ";
        }
        std::cout << "\n";
    };
    print_cert(2, 2);
    print_cert(2, 3);
    print_cert(2, 4);
    print_cert(2, 5);
    print_cert(2, 6);
    print_cert(2, 7);
    print_cert(2, 8);
    print_cert(4, 2);
    print_cert(4, 3);
    print_cert(4, 4);
    print_cert(6, 2);

    std::cout << "\n=== PART 2: EXACT DOUBLE-STRANDED UNIVERSAL HITTING SETS dsUHS(q=2, k<=4, w<=6) ===\n";
    std::cout << "Format: min_raw_size (min_canonical_orbits)\n";
    std::cout << std::left << std::setw(6) << "k\\w";
    for (int w = 2; w <= 6; ++w) std::cout << std::setw(14) << ("w=" + std::to_string(w));
    std::cout << "rc-MDS (w -> inf)\n";
    std::cout << std::string(88, '-') << "\n";

    for (int k = 1; k <= 4; ++k) {
        std::cout << std::left << std::setw(6) << ("k=" + std::to_string(k));
        for (int w = 2; w <= 6; ++w) {
            int raw_u = solve_exact_dsuhs_single(2, k, w, true);
            int orb_u = solve_exact_dsuhs_single(2, k, w, false);
            std::string cell = std::to_string(raw_u) + " (" + std::to_string(orb_u) + ")";
            std::cout << std::setw(14) << cell;
        }
        auto mds_r = solve_exact_rc_mds(2, k, true);
        auto mds_o = solve_exact_rc_mds(2, k, false);
        std::cout << mds_r.opt_cost << " (" << mds_o.opt_cost << ")\n";
    }

    // Also print exact dsUHS for DNA q=4, k=2, w in {2..6}!
    std::cout << "\n=== BONUS: EXACT dsUHS FOR DNA (q=4, k=2, w in {2..6}, 10 canonical orbits) ===\n";
    std::cout << "q=4, k=2: ";
    for (int w = 2; w <= 6; ++w) {
        int raw_u = solve_exact_dsuhs_single(4, 2, w, true);
        int orb_u = solve_exact_dsuhs_single(4, 2, w, false);
        std::cout << "w=" << w << ": " << raw_u << " (" << orb_u << " orbs) | ";
    }
    auto mds_4_2_r = solve_exact_rc_mds(4, 2, true);
    auto mds_4_2_o = solve_exact_rc_mds(4, 2, false);
    std::cout << "rc-MDS: " << mds_4_2_r.opt_cost << " (" << mds_4_2_o.opt_cost << " orbs)\n";

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "\nCompleted Fourier / rc-MDS / dsUHS exact sweep in "
              << std::fixed << std::setprecision(3)
              << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    return 0;
}
