// Independent floating-point empirical diagnostic (separate from the exact rational proof)
// checking intermediate inequalities in the proof of Chollet's Permanent Conjecture
// for orders n = 7, 8, 9, 10 across 7,000 complex Hermitian PSD matrices.
// Exits with status 0 iff all checks pass within floating-point tolerance; exits 1 otherwise.

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <vector>

using cd = std::complex<double>;

double perm_glynn_real(const double* M, int n) {
    constexpr int MAXN = 12;
    double rs[MAXN];
    for (int i = 0; i < n; ++i) { double s = 0; for (int j = 0; j < n; ++j) s += M[i*n+j]; rs[i] = s; }
    uint64_t steps = 1ULL << (n - 1);
    double acc = 0, sign = 1;
    uint64_t pg = 0;
    for (uint64_t st = 0; st < steps; ++st) {
        if (st > 0) {
            uint64_t g = st ^ (st >> 1), d = g ^ pg;
            int col = __builtin_ctzll(d) + 1;
            double ch = (g & d) ? -2.0 : 2.0;
            sign = -sign;
            for (int i = 0; i < n; ++i) rs[i] += ch * M[i*n+col];
            pg = g;
        }
        double p = sign; for (int i = 0; i < n; ++i) p *= rs[i];
        acc += p;
    }
    return acc / static_cast<double>(steps);
}

cd perm_glynn_complex(const cd* M, int n) {
    constexpr int MAXN = 12;
    cd rs[MAXN];
    for (int i = 0; i < n; ++i) { cd s(0,0); for (int j = 0; j < n; ++j) s += M[i*n+j]; rs[i] = s; }
    uint64_t steps = 1ULL << (n - 1);
    cd acc(0,0);
    double sign = 1;
    uint64_t pg = 0;
    for (uint64_t st = 0; st < steps; ++st) {
        if (st > 0) {
            uint64_t g = st ^ (st >> 1), d = g ^ pg;
            int col = __builtin_ctzll(d) + 1;
            double ch = (g & d) ? -2.0 : 2.0;
            sign = -sign;
            for (int i = 0; i < n; ++i) rs[i] += ch * M[i*n+col];
            pg = g;
        }
        cd p(sign, 0); for (int i = 0; i < n; ++i) p *= rs[i];
        acc += p;
    }
    return acc / static_cast<double>(steps);
}

double min_eig_real_sym(const std::vector<double>& M, int n) {
    for (double v : M) {
        if (!std::isfinite(v)) return std::numeric_limits<double>::quiet_NaN();
    }
    std::vector<double> A = M;
    for (int it = 0; it < 400; ++it) {
        int p = 0, q = 1; double mx = 0;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
            double v = std::abs(A[i*n+j]);
            if (!std::isfinite(v)) return std::numeric_limits<double>::quiet_NaN();
            if (v > mx) { mx = v; p = i; q = j; }
        }
        if (mx < 1e-14) break;
        double th = (std::abs(A[p*n+p]-A[q*n+q]) < 1e-15) ? M_PI/4.0 : 0.5*std::atan2(2*A[p*n+q], A[q*n+q]-A[p*n+p]);
        double co = std::cos(th), si = std::sin(th);
        for (int i = 0; i < n; ++i) if (i != p && i != q) {
            double aip = A[i*n+p], aiq = A[i*n+q];
            A[i*n+p] = A[p*n+i] = co*aip - si*aiq;
            A[i*n+q] = A[q*n+i] = si*aip + co*aiq;
        }
        double app = A[p*n+p], aqq = A[q*n+q], apq = A[p*n+q];
        A[p*n+p] = co*co*app - 2*si*co*apq + si*si*aqq;
        A[q*n+q] = si*si*app + 2*si*co*apq + co*co*aqq;
        A[p*n+q] = A[q*n+p] = 0;
    }
    if (!std::isfinite(A[0])) return std::numeric_limits<double>::quiet_NaN();
    double mn = A[0];
    for (int i = 1; i < n; ++i) {
        double di = A[i*n+i];
        if (!std::isfinite(di)) return std::numeric_limits<double>::quiet_NaN();
        if (di < mn) mn = di;
    }
    return mn;
}

double min_eig_herm(const std::vector<cd>& M, int n) {
    int N = 2 * n;
    std::vector<double> A(N * N);
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
        A[i*N + j] = M[i*n+j].real();
        A[(i+n)*N + (j+n)] = M[i*n+j].real();
        A[i*N + (j+n)] = -M[i*n+j].imag();
        A[(i+n)*N + j] = M[i*n+j].imag();
    }
    return min_eig_real_sym(A, N);
}

struct Piece {
    double r_lo, r_hi;
    double t1[3], t2[3], mu[3];
    double eval(const double c[3], double r) const { return c[0] + c[1]*r + c[2]*r*r; }
};

struct OrderConfig {
    int n;
    double eps_small;
    std::vector<Piece> pieces;
};

int audit_order(const OrderConfig& cfg, int trials) {
    int n = cfg.n, q = n - 2;
    int D_n = (n % 2 == 0) ? (n - 1) : n;
    std::mt19937_64 rng(77777ULL * n + 202611ULL);
    std::normal_distribution<double> nd(0.0, 1.0);
    std::uniform_real_distribution<double> ud(0.0, 1.0);

    int cnt_small = 0, cnt_db = 0, cnt_r1 = 0, cnt_uncovered = 0;
    double min_lieb_ratio = 1e9;
    double max_small_ratio = 0.0;
    double min_n10_R1_ratio = 1e9, min_n10_R2_ratio = 1e9;
    double max_n10_tr3_ratio = 0.0, max_n10_trL_ratio = 0.0;
    double min_eig_S = 1e9, min_eig_T0 = 1e9, min_eig_diff = 1e9;
    double min_lo_check = 1e9;
    double max_up_check = 0.0;
    double max_mon_check = 0.0;
    double max_chollet_q = 0.0;
    double min_r1_lo = 1e9, max_r1_up = 0.0;
    double max_F = 0.0;

    // Precompute n=10 small-entry constants
    const double eps10 = 9.0 / 25.0, E10 = eps10 * eps10, c3_10 = 19.0 / 25.0;
    const double M10 = 3.0 * c3_10 * E10;
    double L6_10 = 0.0;
    for (int k = 1; k <= 6; ++k) L6_10 += ((k % 2 == 1) ? 1.0 : -1.0) * std::pow(M10, k - 1) / k;
    const double a1_10 = c3_10 / (10.0 * E10);
    const double a2_10 = c3_10 * L6_10 / (5.0 * E10);

    int nonfinite_violations = 0;
    auto check_finite_val = [&](double val, const char* name, int tr) -> bool {
        if (!std::isfinite(val)) {
            std::cerr << "  [FAIL] n=" << n << " trial=" << tr << " non-finite " << name << "\n";
            ++nonfinite_violations;
            return false;
        }
        return true;
    };
    auto acc_min = [&](double& acc, double val, const char* name, int tr) {
        if (check_finite_val(val, name, tr) && val < acc) acc = val;
    };
    auto acc_max = [&](double& acc, double val, const char* name, int tr) {
        if (check_finite_val(val, name, tr) && val > acc) acc = val;
    };

    for (int tr = 0; tr < trials; ++tr) {
        int rank = 2 + (tr % (n - 1));
        std::vector<cd> U(n * rank);
        for (int i = 0; i < n; ++i) {
            double nm = 0;
            for (int k = 0; k < rank; ++k) { U[i*rank+k] = cd(nd(rng), nd(rng)); nm += std::norm(U[i*rank+k]); }
            for (int k = 0; k < rank; ++k) U[i*rank+k] /= std::sqrt(nm);
        }
        // On 1/10 of trials, force exact r = 1 edge case (duplicate last row with random phase)!
        bool force_r1 = (tr % 10 == 9);
        if (force_r1) {
            double ph = 2.0 * M_PI * ud(rng);
            cd rot(std::cos(ph), std::sin(ph));
            for (int k = 0; k < rank; ++k) U[(n-1)*rank+k] = rot * U[(n-2)*rank+k];
        }
        std::vector<cd> A(n * n);
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            cd s(0,0); for (int k = 0; k < rank; ++k) s += U[i*rank+k] * std::conj(U[j*rank+k]);
            A[i*n+j] = s;
        }
        // On 1/3 of non-r1 trials, shrink off-diagonals into small-entry regime [0, eps_small]
        if (!force_r1 && tr % 3 == 0 && cfg.eps_small > 0) {
            double mx = 0;
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) mx = std::max(mx, std::abs(A[i*n+j]));
            double target = (tr % 6 == 0) ? cfg.eps_small * (0.95 + 0.05 * ud(rng)) : cfg.eps_small * (0.1 + 0.9 * ud(rng));
            double scale = (mx > 1e-12) ? std::min(1.0, target / mx) : 1.0;
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j) A[i*n+j] *= scale;
        }
        // Find max off-diagonal entry (bi, bj)
        int bi = 0, bj = 1;
        double rmax = -1.0;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
            double v = std::abs(A[i*n+j]);
            if (v > rmax) { rmax = v; bi = i; bj = j; }
        }
        // Permute (bi, bj) to (n-2, n-1)
        std::vector<int> perm(n);
        int pos = 0;
        for (int i = 0; i < n; ++i) if (i != bi && i != bj) perm[pos++] = i;
        perm[n-2] = bi; perm[n-1] = bj;
        std::vector<cd> Ap(n * n);
        std::vector<double> AA(n * n);
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) Ap[i*n+j] = A[perm[i]*n + perm[j]];
        A.swap(Ap);
        cd z = A[(n-2)*n + (n-1)];
        double r = std::abs(z);
        if (r > 1e-14) {
            cd ph = z / r;
            for (int i = 0; i < n; ++i) { A[i*n + (n-1)] *= std::conj(ph); A[(n-1)*n + i] *= ph; }
            A[(n-1)*n + (n-1)] = cd(1.0, 0.0);
        }
        for (int idx = 0; idx < n*n; ++idx) AA[idx] = std::norm(A[idx]);

        double perA = perm_glynn_complex(A.data(), n).real();
        double perAA = perm_glynn_real(AA.data(), n);
        if (!std::isfinite(perA) || !std::isfinite(perAA) || perA <= 0.0 || perAA < -1e-12) {
            std::cerr << "  [FAIL] n=" << n << " trial=" << tr << " invalid permanent values\n";
            ++cnt_uncovered;
            continue;
        }
        acc_max(max_F, perAA / (perA * perA), "F(A)", tr);

        double s_sum = 0;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) s_sum += AA[i*n+j];
        acc_min(min_lieb_ratio, perA / (1.0 + s_sum / D_n), "lieb_ratio", tr);

        bool covered = false;
        if (r <= cfg.eps_small + 1e-12) {
            covered = true;
            cnt_small++;
            if (n < 10) {
                acc_max(max_small_ratio, perAA / (1.0 + 2.0 * s_sum / D_n), "small_ratio", tr);
            } else {
                double u2 = 2.0 * E10 * s_sum;
                double R1 = std::pow(1.0 + a1_10 * u2, 2);
                double R2 = 1.0, term = 1.0;
                for (int j = 1; j <= 6; ++j) { term *= (a2_10 * u2) / j; R2 += term; }
                bool r1_ok = check_finite_val(R1, "R1", tr);
                bool r2_ok = check_finite_val(R2, "R2", tr);
                if (r1_ok) acc_min(min_n10_R1_ratio, (perA * perA) / R1, "n10_R1_ratio", tr);
                if (r2_ok) acc_min(min_n10_R2_ratio, (perA * perA) / R2, "n10_R2_ratio", tr);
                if (r1_ok && r2_ok) acc_max(max_small_ratio, perAA / std::max(R1, R2), "n10_small_ratio", tr);

                std::vector<double> X(n * n, 0.0), Xk(n * n, 0.0), Xnext(n * n, 0.0);
                double N2 = 0.0;
                for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (i != j) { X[i*n+j] = AA[i*n+j]; N2 += AA[i*n+j]*AA[i*n+j]; }
                double N = std::sqrt(N2);
                if (N > 1e-12) {
                    Xk = X;
                    for (int L = 2; L <= 10; ++L) {
                        std::fill(Xnext.begin(), Xnext.end(), 0.0);
                        for (int i = 0; i < n; ++i) for (int k = 0; k < n; ++k) {
                            double xik = Xk[i*n+k];
                            for (int j = 0; j < n; ++j) Xnext[i*n+j] += xik * X[k*n+j];
                        }
                        Xk.swap(Xnext);
                        double trL = 0.0;
                        for (int i = 0; i < n; ++i) trL += Xk[i*n+i];
                        double rhoL = (L == 2) ? 1.0 :
                                      (L == 3) ? 17.0 / 20.0 :
                                      (L % 2 == 0) ? std::pow(0.9, L/2 - 1) : std::pow(0.9, (L-1)/2 - 1) * (19.0 / 20.0);
                        double ratio = trL / (rhoL * std::pow(N, L));
                        if (L == 3) acc_max(max_n10_tr3_ratio, ratio, "n10_tr3_ratio", tr);
                        else if (L >= 4) acc_max(max_n10_trL_ratio, ratio, "n10_trL_ratio", tr);
                    }
                }
            }
        }

        if (r >= 0.999999) {
            covered = true;
            cnt_r1++;
            const double t = 5.0 / 3.0, M = 54.0 / 25.0;
            std::vector<cd> v(q), S(q*q), Bt(q*q);
            std::vector<double> BtB(q*q), T(q*q), Mmid(q*q);
            for (int i = 0; i < q; ++i) v[i] = A[i*n + (n-1)];
            for (int i = 0; i < q; ++i) for (int j = 0; j < q; ++j) {
                cd vvg = v[i] * std::conj(v[j]);
                S[i*q+j] = A[i*n+j] - vvg;
                Bt[i*q+j] = S[i*q+j] + t * vvg;
                BtB[i*q+j] = std::norm(Bt[i*q+j]);
                double wwg = std::norm(v[i]) * std::norm(v[j]);
                T[i*q+j] = AA[i*n+j] - wwg;
                Mmid[i*q+j] = T[i*q+j] + t * t * wwg;
            }
            double perBt = perm_glynn_complex(Bt.data(), q).real();
            double perMmid = perm_glynn_real(Mmid.data(), q);
            acc_min(min_r1_lo, perA / (std::sqrt(M) * perBt), "r1_lo", tr);
            acc_max(max_r1_up, perAA / (M * perMmid), "r1_up", tr);
        } else {
            const Piece* pc = nullptr;
            for (const auto& cand : cfg.pieces) {
                if (r >= cand.r_lo - 1e-12 && r <= cand.r_hi + 1e-12) { pc = &cand; break; }
            }
            if (pc != nullptr) {
                covered = true;
                cnt_db++;
                double c = 0.5*(1.0 + r), s = 0.5*(1.0 - r), c2 = c*c + s*s, s2 = 2.0*c*s;
                std::vector<cd> xp(q), xm(q), S(q*q), Rp(q*q), Rm(q*q), Bt(q*q);
                std::vector<double> BtB(q*q), yp(q), ym(q), T0(q*q), Mmid(q*q), Diff(q*q);
                for (int i = 0; i < q; ++i) {
                    xp[i] = (A[i*n + (n-2)] + A[i*n + (n-1)]) / (2.0 * std::sqrt(c));
                    xm[i] = (A[i*n + (n-2)] - A[i*n + (n-1)]) / (2.0 * std::sqrt(s));
                    yp[i] = (AA[i*n + (n-2)] + AA[i*n + (n-1)]) / (2.0 * std::sqrt(c2));
                    ym[i] = (AA[i*n + (n-2)] - AA[i*n + (n-1)]) / (2.0 * std::sqrt(s2));
                }
                double t1 = pc->eval(pc->t1, r), t2 = pc->eval(pc->t2, r), mu = pc->eval(pc->mu, r);
                double detD = c2*t1*t1*t2*t2 - c*c*t1*t1 - s*s*t2*t2;
                double quad = c*c*t2*t2 + s*s*t1*t1 - c2;
                double w1 = detD / quad, w2 = t1 * t2;
                for (int i = 0; i < q; ++i) for (int j = 0; j < q; ++j) {
                    Rp[i*q+j] = xp[i] * std::conj(xp[j]);
                    Rm[i*q+j] = xm[i] * std::conj(xm[j]);
                    S[i*q+j] = A[i*n+j] - Rp[i*q+j] - Rm[i*q+j];
                    Bt[i*q+j] = S[i*q+j] + t1 * Rp[i*q+j] + t2 * Rm[i*q+j];
                    BtB[i*q+j] = std::norm(Bt[i*q+j]);
                    double r2p = yp[i] * yp[j], r2m = ym[i] * ym[j];
                    T0[i*q+j] = AA[i*n+j] - r2p - r2m;
                    Mmid[i*q+j] = T0[i*q+j] + w1 * r2p + w2 * r2m;
                    Diff[i*q+j] = BtB[i*q+j] - Mmid[i*q+j];
                }
                acc_min(min_eig_S, min_eig_herm(S, q), "eig(S)", tr);
                acc_min(min_eig_T0, min_eig_real_sym(T0, q), "eig(T0)", tr);
                acc_min(min_eig_diff, min_eig_real_sym(Diff, q), "eig(Diff)", tr);
                double perBt = perm_glynn_complex(Bt.data(), q).real();
                double perBtB = perm_glynn_real(BtB.data(), q);
                double perMmid = perm_glynn_real(Mmid.data(), q);
                acc_min(min_lo_check, perA / (mu * perBt), "lo_check", tr);
                acc_max(max_up_check, perAA / (mu * mu * perMmid), "up_check", tr);
                acc_max(max_mon_check, perMmid / perBtB, "mon_check", tr);
                acc_max(max_chollet_q, perBtB / (perBt * perBt), "chollet_q", tr);
            }
        }
        if (!covered) ++cnt_uncovered;
    }

    const double tol = 1e-9;
    int violations = nonfinite_violations;
    auto check_ge = [&](const char* name, double val, double bound) {
        if (!std::isfinite(val) || val < bound - tol) {
            std::cerr << "  [FAIL] n=" << n << " " << name << " = " << val << " < " << bound << "\n";
            ++violations;
        }
    };
    auto check_le = [&](const char* name, double val, double bound) {
        if (!std::isfinite(val) || val > bound + tol) {
            std::cerr << "  [FAIL] n=" << n << " " << name << " = " << val << " > " << bound << "\n";
            ++violations;
        }
    };
    if (cnt_uncovered > 0) {
        std::cerr << "  [FAIL] n=" << n << " uncovered/invalid trials = " << cnt_uncovered << "\n";
        violations += cnt_uncovered;
    }
    check_ge("min_lieb_ratio", min_lieb_ratio, 1.0);
    if (cnt_small > 0) {
        check_le("max_small_ratio", max_small_ratio, 1.0);
        if (n == 10) {
            check_ge("min_n10_R1_ratio", min_n10_R1_ratio, 1.0);
            check_ge("min_n10_R2_ratio", min_n10_R2_ratio, 1.0);
            check_le("max_n10_tr3_ratio", max_n10_tr3_ratio, 1.0);
            check_le("max_n10_trL_ratio", max_n10_trL_ratio, 1.0);
        }
    }
    if (cnt_db > 0) {
        check_ge("min_eig_S", min_eig_S, 0.0);
        check_ge("min_eig_T0", min_eig_T0, 0.0);
        check_ge("min_eig_diff", min_eig_diff, 0.0);
        check_ge("min_lo_check", min_lo_check, 1.0);
        check_le("max_up_check", max_up_check, 1.0);
        check_le("max_mon_check", max_mon_check, 1.0);
        check_le("max_chollet_q", max_chollet_q, 1.0);
    }
    if (cnt_r1 > 0) {
        check_ge("min_r1_lo", min_r1_lo, 1.0);
        check_le("max_r1_up", max_r1_up, 1.0);
    }
    check_le("max_F", max_F, 1.0);

    std::cout << std::fixed << std::setprecision(9);
    std::cout << "=== EMPIRICAL DIAGNOSTIC ORDER n = " << n << " (" << trials << " complex PSD matrices; Small="
              << cnt_small << ", DB=" << cnt_db << ", r=1=" << cnt_r1 << ") ===\n";
    std::cout << "  min perA/(1+s/D_n)        [need >= 1]: " << min_lieb_ratio << "\n";
    if (cnt_small > 0) {
        if (n < 10)
            std::cout << "  max perAA/(1+2s/D_n)      [need <= 1]: " << max_small_ratio << "\n";
        else {
            std::cout << "  min perA^2 / R1(u)        [need >= 1]: " << min_n10_R1_ratio << "\n";
            std::cout << "  min perA^2 / R2(u)        [need >= 1]: " << min_n10_R2_ratio << "\n";
            std::cout << "  max perAA / max(R1,R2)    [need <= 1]: " << max_small_ratio << "\n";
            std::cout << "  max tr(X^3)/(rho3*N^3)    [need <= 1]: " << max_n10_tr3_ratio << "\n";
            std::cout << "  max tr(X^L)/(rhoL*N^L)    [need <= 1]: " << max_n10_trL_ratio << "\n";
        }
    }
    std::cout << "  min eig(S)                [need >= 0]: " << min_eig_S << "\n";
    std::cout << "  min eig(T0)               [need >= 0]: " << min_eig_T0 << "\n";
    std::cout << "  min eig(BtB - Mmid)       [need >= 0]: " << min_eig_diff << "\n";
    std::cout << "  min perA/(mu*perBt)       [need >= 1]: " << min_lo_check << "\n";
    std::cout << "  max perAA/(mu^2*perMid)   [need <= 1]: " << max_up_check << "\n";
    std::cout << "  max perMid/perBtB         [need <= 1]: " << max_mon_check << "\n";
    std::cout << "  max Chollet(q=" << q << ")          [need <= 1]: " << max_chollet_q << "\n";
    if (cnt_r1 > 0) {
        std::cout << "  r=1 min perA/(sqrt(M)Bt)  [need >= 1]: " << min_r1_lo << "\n";
        std::cout << "  r=1 max perAA/(M*perMid)  [need <= 1]: " << max_r1_up << "\n";
    }
    std::cout << "  max actual F(A)           [need <= 1]: " << max_F << "\n";
    std::cout << "  order n=" << n << " violations: " << violations << "\n\n";
    return violations;
}

int main() {
    OrderConfig c7{7, -1.0, {
        {0.0, 1.0, {1.42, 0.80, -0.45}, {1.42, -0.60, 0.22}, {1.00, 0.0, 0.50}}
    }};
    OrderConfig c8{8, 0.35, {
        {0.30, 1.0, {1.38, 0.65, -0.28}, {1.40, -0.60, 0.22}, {1.00, 0.0, 0.60}}
    }};
    OrderConfig c9{9, 0.32, {
        {0.32, 1.0, {1.36, 0.58, -0.26}, {1.36, -0.56, 0.22}, {1.03, 0.0, 0.55}}
    }};
    OrderConfig c10{10, 0.36, {
        {0.36, 0.50, {1.50, 0.0, 0.0}, {1.17, 0.0, 0.0}, {1.038, 0.25, 0.0}},
        {0.50, 0.70, {1.59, 0.0, 0.0}, {1.10, 0.0, 0.0}, {0.90,  0.60, 0.0}},
        {0.70, 1.00, {1.61, 0.0, 0.0}, {1.03, 0.0, 0.0}, {1.05,  0.50, 0.0}}
    }};
    int total_violations = 0;
    total_violations += audit_order(c7, 3000);
    total_violations += audit_order(c8, 2000);
    total_violations += audit_order(c9, 1200);
    total_violations += audit_order(c10, 800);
    if (total_violations != 0) {
        std::cerr << "EMPIRICAL DIAGNOSTIC FAILED: " << total_violations << " violation(s).\n";
        return 1;
    }
    std::cout << "EMPIRICAL DIAGNOSTIC PASSED: 0 violations across 7000 complex Hermitian PSD matrices.\n";
    return 0;
}
