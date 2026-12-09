/*
 * verify_duality.c
 * Independent exact-integer verifier for AdditiveSub theorems across all 7,200 games
 *   1 <= m <= 60,  1 <= delta <= 120,  S(m, delta) = {m, m + delta, 2m + delta}.
 *
 * Checks:
 *   1. Universal Wall & Sink Nimber Theorems (all classes {0, 1, 2, 3})
 *   2. Unconditional Winning Ways / Flammenkamp formula W_0 = {w_n} & palindromicity
 *   3. Pure periodicity of v_wall from x = 0 and v_sink from y = 1 with exact least period p(m, delta)
 *   4. Full Sink-Wall Duality (arXiv:2601.18715v3, eq:conj) & inverse eq:conj_inv
 *   5. Corrected Section 3 W_2 = {w_n - s_2 : w_n >= s_2} and refutation of Section 3 typos
 *
 * Compile & run:
 *   gcc -O3 -Wall -Wextra -Werror -o verify_duality verify_duality.c && ./verify_duality
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t gcd_ll(int64_t a, int64_t b) {
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t p_period(int64_t m, int64_t delta) {
    int64_t d = delta % (2 * m);
    if (d <= m) {
        return 3 * m + 2 * delta - d;
    } else {
        int64_t g = gcd_ll(m, d);
        return (m / g) * (m + 2 * delta + d);
    }
}

static int64_t d_jump(int64_t m, int64_t delta) {
    int64_t q = delta / (2 * m);
    int64_t d = delta % (2 * m);
    if (d <= m) return (q + 1) * m;
    return q * m + d;
}

static int64_t n_period(int64_t m, int64_t delta) {
    int64_t q = delta / (2 * m);
    int64_t d = delta % (2 * m);
    if (d <= m) return (q + 1) * m;
    return (m / gcd_ll(m, d)) * (q * m + d);
}

static int64_t w_seq(int64_t m, int64_t delta, int64_t n) {
    int64_t D = d_jump(m, delta);
    return n + m * (n / m) + (m + delta) * (n / D);
}

static int sigma_fn(int v) {
    if (v == 0) return 2;
    if (v == 1) return 1;
    if (v == 2) return 0;
    return v;
}

static int mex3_arr(const int opts[3], int cnt) {
    for (int v = 0; v < 4; ++v) {
        int seen = 0;
        for (int i = 0; i < cnt; ++i) {
            if (opts[i] == v) {
                seen = 1;
                break;
            }
        }
        if (!seen) return v;
    }
    return 3;
}

int main(void) {
    int64_t games = 0;
    int64_t thm1_err = 0, thm2_err = 0;
    int64_t w0_err = 0, w2_err = 0, pal_err = 0;
    int64_t wall_per_err = 0, sink_per_err = 0;
    int64_t least_wall_err = 0, least_sink_err = 0;
    int64_t dual_err = 0, dual_inv_err = 0;

    int *vw = NULL;
    int *vs = NULL;
    int *is_w0 = NULL;
    int64_t cap = 0;

    for (int64_t m = 1; m <= 60; ++m) {
        for (int64_t delta = 1; delta <= 120; ++delta) {
            ++games;
            int64_t s1 = m;
            int64_t s2 = m + delta;
            int64_t s3 = 2 * m + delta;
            int64_t p = p_period(m, delta);
            int64_t N = n_period(m, delta);
            int64_t H = 3 * p + s3 + 5;

            if (H + 1 > cap) {
                cap = H + 1024;
                free(vw);
                free(vs);
                free(is_w0);
                vw = (int *)malloc((size_t)cap * sizeof(int));
                vs = (int *)malloc((size_t)cap * sizeof(int));
                is_w0 = (int *)malloc((size_t)cap * sizeof(int));
                if (!vw || !vs || !is_w0) {
                    fprintf(stderr, "Allocation failed\n");
                    return 1;
                }
            }

            /* 1. Exact DP for v_wall and v_sink up to H */
            vs[0] = 0;
            for (int64_t x = 0; x <= H; ++x) {
                is_w0[x] = 0;
                int opts_w[3];
                int cnt_w = 0;
                if (x >= s1) opts_w[cnt_w++] = vw[x - s1];
                if (x >= s2) opts_w[cnt_w++] = vw[x - s2];
                if (x >= s3) opts_w[cnt_w++] = vw[x - s3];
                vw[x] = mex3_arr(opts_w, cnt_w);

                if (x >= 1) {
                    int opts_s[3];
                    opts_s[0] = (x >= s1) ? vs[x - s1] : 0;
                    opts_s[1] = (x >= s2) ? vs[x - s2] : 0;
                    opts_s[2] = (x >= s3) ? vs[x - s3] : 0;
                    vs[x] = mex3_arr(opts_s, 3);
                }
            }

            /* 2. Generate w_n up to H + s2 and check palindromicity */
            for (int64_t n = 0; ; ++n) {
                int64_t wn = w_seq(m, delta, n);
                if (n < N) {
                    int64_t wmir = w_seq(m, delta, N - 1 - n);
                    if (wn + wmir != p - s3 - 1) ++pal_err;
                }
                if (wn > H) break;
                is_w0[wn] = 1;
            }

            /* 3. Check W_0 = {w_n}, W_2 = {w_n - s2}, Theorems 1 & 2, Periodicity, and Duality */
            int64_t check_lim = 2 * p;
            for (int64_t x = 0; x <= check_lim; ++x) {
                if ((vw[x] == 0) != is_w0[x]) ++w0_err;
                if ((vw[x] == 2) != is_w0[x + s2]) ++w2_err;

                /* Theorem 1 checks */
                int t1_0 = ((x < s1 || vw[x - s1] != 0) &&
                            (x < s2 || vw[x - s2] != 0) &&
                            (x < s3 || vw[x - s3] != 0));
                int t1_1 = (x >= s1 && vw[x - s1] == 0);
                int t1_2 = (vw[x + s2] == 0);
                int exp_w = t1_0 ? 0 : (t1_1 ? 1 : (t1_2 ? 2 : 3));
                if (vw[x] != exp_w) ++thm1_err;

                /* Wall periodicity */
                if (vw[x + p] != vw[x]) ++wall_per_err;

                /* Duality eq:conj */
                int64_t y_dual = p - (x + s2) % p;
                if (vw[x] != sigma_fn(vs[y_dual])) ++dual_err;
            }

            for (int64_t y = 1; y <= check_lim; ++y) {
                /* Theorem 2 checks */
                int t2_0 = (y >= s3 + 1 && vw[y - s3 - 1] == 0);
                int t2_1 = (vw[y - 1] == 0);
                int t2_2 = (y >= s1 + 1 && vw[y - s1 - 1] == 0);
                int exp_s = t2_0 ? 0 : (t2_1 ? 1 : (t2_2 ? 2 : 3));
                if (vs[y] != exp_s) ++thm2_err;

                /* Sink periodicity from y = 1 */
                if (vs[y + p] != vs[y]) ++sink_per_err;

                /* Dual eq:conj_inv */
                int64_t x_dual = (p - (y + s2) % p) % p;
                if (vs[y] != sigma_fn(vw[x_dual])) ++dual_inv_err;
            }

            /* 4. Exact least-period minimality check over [0, p-1] / [1, p] */
            int64_t least_w = p, least_s = p;
            for (int64_t q = 1; q < p; ++q) {
                if (p % q != 0) continue;
                int ok_w = 1, ok_s = 1;
                for (int64_t x = 0; x < p; ++x) {
                    if (vw[x + q] != vw[x]) { ok_w = 0; break; }
                }
                for (int64_t y = 1; y <= p; ++y) {
                    if (vs[y + q] != vs[y]) { ok_s = 0; break; }
                }
                if (ok_w) { least_w = q; break; }
                if (ok_s) { least_s = q; break; }
            }
            if (least_w != p) ++least_wall_err;
            if (least_s != p) ++least_sink_err;
        }
    }

    /* 5. Section 3 typo counterexamples check */
    /* Counterexample 1: S = {2, 5, 7}, m = 2, delta = 3, p = 22 */
    int vw257[26];
    for (int x = 0; x < 26; ++x) {
        int o[3], c = 0;
        if (x >= 2) o[c++] = vw257[x - 2];
        if (x >= 5) o[c++] = vw257[x - 5];
        if (x >= 7) o[c++] = vw257[x - 7];
        vw257[x] = mex3_arr(o, c);
    }
    int64_t typo_pos = (22 - (w_seq(2, 3, 0) + 2) % 22) % 22;
    if (typo_pos != 20 || vw257[typo_pos] != 3) {
        fprintf(stderr, "Counterexample 1 failed: pos=%lld v=%d\n",
                (long long)typo_pos, vw257[typo_pos]);
        return 1;
    }

    /* Counterexample 2: S = {2, 3, 5}, m = 2, delta = 1, p = 7 */
    int vw235[15], vs235[15];
    vs235[0] = 0;
    for (int x = 0; x < 15; ++x) {
        int ow[3], cw = 0;
        if (x >= 2) ow[cw++] = vw235[x - 2];
        if (x >= 3) ow[cw++] = vw235[x - 3];
        if (x >= 5) ow[cw++] = vw235[x - 5];
        vw235[x] = mex3_arr(ow, cw);
        if (x >= 1) {
            int os[3] = {
                (x >= 2) ? vs235[x - 2] : 0,
                (x >= 3) ? vs235[x - 3] : 0,
                (x >= 5) ? vs235[x - 5] : 0
            };
            vs235[x] = mex3_arr(os, 3);
        }
    }
    if (vs235[7] != 0 || vw235[14 + 3 - 7] != 1 || vw235[14 - 3 - 7] != 2) {
        fprintf(stderr, "Counterexample 2 failed\n");
        return 1;
    }

    free(vw);
    free(vs);
    free(is_w0);

    printf("Verified %lld games (1 <= m <= 60, 1 <= delta <= 120):\n", (long long)games);
    printf("  thm1_err       : %lld\n", (long long)thm1_err);
    printf("  thm2_err       : %lld\n", (long long)thm2_err);
    printf("  w0_err         : %lld\n", (long long)w0_err);
    printf("  w2_err         : %lld\n", (long long)w2_err);
    printf("  pal_err        : %lld\n", (long long)pal_err);
    printf("  wall_per_err   : %lld\n", (long long)wall_per_err);
    printf("  sink_per_err   : %lld\n", (long long)sink_per_err);
    printf("  least_wall_err : %lld\n", (long long)least_wall_err);
    printf("  least_sink_err : %lld\n", (long long)least_sink_err);
    printf("  dual_err       : %lld\n", (long long)dual_err);
    printf("  dual_inv_err   : %lld\n", (long long)dual_inv_err);
    printf("  sec3_w2_typo   : S={2,5,7} [-w0 - s1]_22 = %lld has v_wall = %d != 2 (PASS)\n",
           (long long)typo_pos, vw257[typo_pos]);
    printf("  sec3_sign_typo : S={2,3,5} v_sink(7)=%d, v_wall(14+3-7)=%d != 2, v_wall(14-3-7)=%d (PASS)\n",
           vs235[7], vw235[10], vw235[4]);

    int64_t total_err = thm1_err + thm2_err + w0_err + w2_err + pal_err +
                        wall_per_err + sink_per_err + least_wall_err + least_sink_err +
                        dual_err + dual_inv_err;
    return total_err == 0 ? 0 : 1;
}
