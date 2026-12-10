#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int gcd_int(int a, int b) {
    while (b != 0) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int gcd3(int a, int b, int c) {
    return gcd_int(gcd_int(a, b), c);
}

static int mex_mask(unsigned mask) {
    int v = 0;
    while (mask & (1u << v)) {
        v++;
    }
    return v;
}

static int submod(int a, int b, int p) {
    int r = (a - (b % p)) % p;
    if (r < 0) r += p;
    return r;
}

static void compute_vwall3(int s1, int s2, int s3, int *g, int N) {
    for (int x = 0; x < N; x++) {
        unsigned mask = 0;
        if (x >= s1) mask |= (1u << g[x - s1]);
        if (x >= s2) mask |= (1u << g[x - s2]);
        if (x >= s3) mask |= (1u << g[x - s3]);
        g[x] = mex_mask(mask);
    }
}

static int rev_mex3(const int *g, int s1, int s2, int s3, int x) {
    unsigned mask = (1u << g[x + s1]) | (1u << g[x + s2]) | (1u << g[x + s3]);
    return mex_mask(mask);
}

static int fwd_mex3(const int *g, int s1, int s2, int s3, int x) {
    unsigned mask = 0;
    if (x >= s1) mask |= (1u << g[x - s1]);
    if (x >= s2) mask |= (1u << g[x - s2]);
    if (x >= s3) mask |= (1u << g[x - s3]);
    return mex_mask(mask);
}

static int check_cond_a(const int *g, int q, int p, int s1, int s3) {
    for (int w = 0; w < p; w++) {
        if (g[q + w] != 0) continue;
        int d = -1;
        for (int k = 1; k <= p; k++) {
            int idx = submod(w, k * s1, p);
            if (g[q + idx] == 0) {
                d = k;
                break;
            }
        }
        if (d < 0) return 0;
        if (d >= 4 && (d % 2 == 0)) {
            int z1 = g[q + submod(w + s3, s1, p)];
            int z2 = g[q + submod(w + s3, 3 * s1, p)];
            if (z1 == 0 || z2 != 0) return 0;
        }
    }
    return 1;
}

static int find_period_and_preperiod(int s1, int s2, int s3, int **out_g, int *out_N, int *out_q, int *out_p) {
    int cap = 4096;
    while (cap <= 262144) {
        int *g = (int *)malloc((size_t)cap * sizeof(int));
        if (!g) {
            fprintf(stderr, "OOM allocating %d ints\n", cap);
            exit(1);
        }
        compute_vwall3(s1, s2, s3, g, cap);
        int match = -1;
        for (int i = cap - s3 - 1; i >= 0; i--) {
            if (memcmp(&g[i], &g[cap - s3], (size_t)s3 * sizeof(int)) == 0) {
                match = i;
                break;
            }
        }
        if (match >= 0) {
            int p = (cap - s3) - match;
            int q = match;
            while (q > 0 && g[q - 1] == g[q - 1 + p]) {
                q--;
            }
            if (q + 2 * p + 2 * s3 + 10 <= cap) {
                *out_g = g;
                *out_N = cap;
                *out_q = q;
                *out_p = p;
                return 1;
            }
        }
        free(g);
        cap *= 2;
    }
    return 0;
}

static void verify_conjecture1(void) {
    long long total_triples = 0;
    long long ferguson_ok = 0;
    long long tp_eq_tm_ok = 0;
    long long fail_only_3_2_ok = 0;
    long long cond_a_true = 0;
    long long rev_eventual_true = 0;
    long long rev_global_true = 0;
    long long cond_a_yes_ev_yes = 0;
    long long cond_a_yes_ev_no = 0;
    long long cond_a_no_ev_yes = 0;
    long long cond_a_no_ev_no = 0;
    long long cond_a_yes_glob_no = 0;
    int max_p = 0, max_q = 0;

    for (int s3 = 3; s3 <= 80; s3++) {
        for (int s2 = 2; s2 < s3; s2++) {
            for (int s1 = 1; s1 < s2; s1++) {
                if (gcd3(s1, s2, s3) != 1) continue;
                total_triples++;

                int *g = NULL;
                int N = 0, q = 0, p = 0;
                if (!find_period_and_preperiod(s1, s2, s3, &g, &N, &q, &p)) {
                    fprintf(stderr, "FAIL: no period found for (%d,%d,%d)\n", s1, s2, s3);
                    exit(1);
                }
                if (p > max_p) max_p = p;
                if (q > max_q) max_q = q;

                for (int x = 0; x < q + p + s3; x++) {
                    if (g[x] < 0 || g[x] >= 4) {
                        fprintf(stderr, "FAIL: vWall3 >= 4 at (%d,%d,%d) x=%d\n", s1, s2, s3, x);
                        exit(1);
                    }
                    int cond_ferg = (x >= s1 && g[x - s1] == 0);
                    if ((g[x] == 1) != cond_ferg) {
                        fprintf(stderr, "FAIL: Ferguson pairing at (%d,%d,%d) x=%d\n", s1, s2, s3, x);
                        exit(1);
                    }
                }
                ferguson_ok++;

                int tp = 0, tm = 0;
                int ev_ok = 1;
                for (int w = 0; w < p; w++) {
                    int x = q + w;
                    int ap = (g[q + ((w + s1) % p)] == 0) &&
                             (g[q + ((w + s2) % p)] == 0) &&
                             (g[q + ((w + s3) % p)] == 0);
                    int am = (g[q + submod(w, s1, p)] == 0) &&
                             (g[q + submod(w, s2, p)] == 0) &&
                             (g[q + submod(w, s3, p)] == 0);
                    if (ap) tp++;
                    if (am) tm++;
                    int rm = rev_mex3(g, s1, s2, s3, x);
                    if ((g[x] == 0) != (rm == 0)) {
                        fprintf(stderr, "FAIL: zero equivalence failed at (%d,%d,%d) x=%d\n",
                                s1, s2, s3, x);
                        exit(1);
                    }
                    if (g[x] != rm) {
                        ev_ok = 0;
                        if (!(g[x] == 3 && rm == 2 && g[x + s1] == 0)) {
                            fprintf(stderr, "FAIL: reverse-mex failure not (3,2) before 0 at (%d,%d,%d) x=%d\n",
                                    s1, s2, s3, x);
                            exit(1);
                        }
                    }
                }
                if (tp != tm) {
                    fprintf(stderr, "FAIL: T+ != T- at (%d,%d,%d): %d vs %d\n", s1, s2, s3, tp, tm);
                    exit(1);
                }
                tp_eq_tm_ok++;
                fail_only_3_2_ok++;

                int glob_ok = ev_ok;
                if (glob_ok) {
                    for (int x = 0; x < q; x++) {
                        if (g[x] != rev_mex3(g, s1, s2, s3, x)) {
                            glob_ok = 0;
                            break;
                        }
                    }
                }

                int ca = check_cond_a(g, q, p, s1, s3);
                if (ca) cond_a_true++;
                if (ev_ok) rev_eventual_true++;
                if (glob_ok) rev_global_true++;
                if (ca && ev_ok) cond_a_yes_ev_yes++;
                if (ca && !ev_ok) cond_a_yes_ev_no++;
                if (!ca && ev_ok) cond_a_no_ev_yes++;
                if (!ca && !ev_ok) cond_a_no_ev_no++;
                if (ca && !glob_ok) cond_a_yes_glob_no++;

                free(g);
            }
        }
    }

    if (total_triples != 69256) {
        fprintf(stderr, "FAIL: expected 69256 primitive triples, got %lld\n", total_triples);
        exit(1);
    }

    /* Specific witness: S = {1, 4, 10} */
    {
        int *g = NULL;
        int N = 0, q = 0, p = 0;
        if (!find_period_and_preperiod(1, 4, 10, &g, &N, &q, &p)) exit(1);
        if (q != 16 || p != 11) {
            fprintf(stderr, "FAIL: {1,4,10} expected q=16 p=11, got q=%d p=%d\n", q, p);
            exit(1);
        }
        if (!check_cond_a(g, 16, 11, 1, 10)) {
            fprintf(stderr, "FAIL: {1,4,10} Cond(a) expected true\n");
            exit(1);
        }
        for (int w = 0; w < 11; w++) {
            if (g[16 + w] != rev_mex3(g, 1, 4, 10, 16 + w)) {
                fprintf(stderr, "FAIL: {1,4,10} eventual revMex failed at 16+%d\n", w);
                exit(1);
            }
        }
        int rm10 = rev_mex3(g, 1, 4, 10, 10);
        if (g[10] != 3 || rm10 != 0) {
            fprintf(stderr, "FAIL: {1,4,10} at x=10 expected g=3, rev=0, got %d, %d\n", g[10], rm10);
            exit(1);
        }
        free(g);
    }

    /* Abstract cycle witness: gCyc7 on p = 7, S = {3, 4, 6} */
    {
        const int cyc[7] = {0, 2, 0, 1, 3, 1, 2};
        int buf[21];
        for (int i = 0; i < 21; i++) buf[i] = cyc[i % 7];
        for (int r = 0; r < 7; r++) {
            int f = fwd_mex3(buf, 3, 4, 6, 7 + r);
            int rv = rev_mex3(buf, 3, 4, 6, r);
            int ferg = (buf[r] == 0);
            if (buf[r] != f || buf[r] != rv || (buf[r + 3] == 1) != ferg) {
                fprintf(stderr, "FAIL: gCyc7 failed property at r=%d\n", r);
                exit(1);
            }
        }
        if (check_cond_a(buf, 0, 7, 3, 6) != 0) {
            fprintf(stderr, "FAIL: gCyc7 expected Cond(a) = false\n");
            exit(1);
        }
    }

    printf("[CONJ 1] primitive triples (s3 <= 80): %lld (max q=%d, max p=%d)\n", total_triples, max_q, max_p);
    printf("  Ferguson pairing PASS: %lld/%lld\n", ferguson_ok, total_triples);
    printf("  T+ == T-         PASS: %lld/%lld\n", tp_eq_tm_ok, total_triples);
    printf("  Fail==(3,2)      PASS: %lld/%lld\n", fail_only_3_2_ok, total_triples);
    printf("  Cond(a)=true: %lld | RevMexEventual=true: %lld | RevMexGlobal=true: %lld\n",
           cond_a_true, rev_eventual_true, rev_global_true);
    printf("  Contingency (CondA, EventualRevMex): TT=%lld TF=%lld FT=%lld FF=%lld | CondA=true,GlobalRevMex=false: %lld\n",
           cond_a_yes_ev_yes, cond_a_yes_ev_no, cond_a_no_ev_yes, cond_a_no_ev_no, cond_a_yes_glob_no);
    printf("  Witnesses {1,4,10} (q=16,p=11, fails x=10) & gCyc7 (p=7, fails CondA): PASS\n");
}

static void verify_conjecture2(void) {
    long long pairs = 0;
    for (int m = 1; m <= 60; m++) {
        for (int delta = 1; delta <= 60; delta++) {
            int s1 = m;
            int s2 = m + delta;
            int s3 = 2 * m + delta;
            int *g = NULL;
            int N = 0, q = 0, p = 0;
            if (!find_period_and_preperiod(s1, s2, s3, &g, &N, &q, &p)) {
                fprintf(stderr, "FAIL: Conj 2 no period for m=%d delta=%d\n", m, delta);
                exit(1);
            }
            if (q != 0) {
                fprintf(stderr, "FAIL: Conj 2 expected q=0 for additive m=%d delta=%d, got q=%d\n", m, delta, q);
                exit(1);
            }
            for (int x = 0; x < p + s3 + 5; x++) {
                if (g[x] != rev_mex3(g, s1, s2, s3, x)) {
                    fprintf(stderr, "FAIL: Conj 2 global rev-mex failed for m=%d delta=%d at x=%d\n", m, delta, x);
                    exit(1);
                }
            }
            if (!check_cond_a(g, 0, p, s1, s3)) {
                fprintf(stderr, "FAIL: Conj 2 Cond(a) failed for m=%d delta=%d\n", m, delta);
                exit(1);
            }
            free(g);
            pairs++;
        }
    }
    printf("[CONJ 2] additive family {m, m+delta, 2m+delta} (1<=m,delta<=60): %lld/%lld PASS (all q=0, global rev-mex & Cond(a))\n",
           pairs, pairs);
}

static void compute_pass_nim(int s1, int s2, int s3, int *g0, int *g1, int *h1, int N) {
    compute_vwall3(s1, s2, s3, g0, N);
    g1[0] = 0;
    unsigned m0 = 0;
    m0 |= (1u << g0[0]);
    h1[0] = mex_mask(m0);
    for (int x = 1; x < N; x++) {
        unsigned mg = (1u << g0[x]);
        unsigned mh = (1u << g0[x]);
        if (x >= s1) { mg |= (1u << g1[x - s1]); mh |= (1u << h1[x - s1]); }
        if (x >= s2) { mg |= (1u << g1[x - s2]); mh |= (1u << h1[x - s2]); }
        if (x >= s3) { mg |= (1u << g1[x - s3]); mh |= (1u << h1[x - s3]); }
        g1[x] = mex_mask(mg);
        h1[x] = mex_mask(mh);
    }
}

static int rev_mex4(const int *g, int s1, int s2, int s3, int x) {
    unsigned mask = (1u << g[x + s1]) | (1u << g[x + s2]) | (1u << g[x + s3]);
    return mex_mask(mask);
}

static int famA_per(int n, int r) {
    if (r < 2 * n - 4) return 2 + (r % 2);
    if (r == 2 * n - 4) return 0;
    if (r == 2 * n - 3) return 1;
    if (r == 2 * n - 2) return 2;
    if (r < 4 * n - 4) return r % 2;
    if (r == 4 * n - 4) return 2;
    if (r == 4 * n - 3) return 3;
    if (r == 4 * n - 2) return 0;
    return 3;
}

static int famA_g1_closed(int n, int k) {
    if (k == 0) return 0;
    if (k == 1) return 2;
    if (k < 2 * n + 1) return (k + 1) % 2;
    if (k == 2 * n + 1) return 4;
    if (k == 2 * n + 2) return 0;
    if (k < 4 * n + 1) return 2 + (k + 1) % 2;
    if (k == 4 * n + 1) return 0;
    if (k == 4 * n + 2) return 1;
    if (k == 4 * n + 3) return 3;
    if (k < 6 * n + 1) return (k + 1) % 2;
    if (k == 6 * n + 1) return 2;
    if (k == 6 * n + 2) return 3;
    if (k == 6 * n + 3) return 0;
    if (k == 6 * n + 4) return 4;
    return famA_per(n, (k - (6 * n + 5)) % (4 * n));
}

static int famA_h1_closed(int n, int k) {
    return ((k + 1) % 2) + 2 * ((k / (2 * n)) % 2);
}

static void verify_conjecture3(void) {
    long long split_checks = 0;
    long long famA_cases = 0, famB_cases = 0, famC_cases = 0;
    long long cexA_cases = 0, cexB_cases = 0, cexC_cases = 0;

    for (int a = 1; a <= 6; a++) {
        for (int n = 1; n <= 15; n++) {
            /* Family (a): {a, 2*n*a, (2*n+1)*a} */
            {
                int s1 = a, s2 = 2 * n * a, s3 = (2 * n + 1) * a;
                int period = 4 * n * a;
                int thr = a * (6 * n + 4) + 1;
                int X = thr + 2 * period + s3 + 10;
                int N = X + s3 + period + 10;
                int *g0 = malloc((size_t)N * sizeof(int));
                int *g1 = malloc((size_t)N * sizeof(int));
                int *h1 = malloc((size_t)N * sizeof(int));
                int *bg0 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bg1 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bh1 = malloc((size_t)(N / a + 5) * sizeof(int));
                compute_pass_nim(s1, s2, s3, g0, g1, h1, N);
                compute_pass_nim(1, 2 * n, 2 * n + 1, bg0, bg1, bh1, N / a + 5);

                for (int x = 0; x < N; x++) {
                    int expected = (x % a == 0) ? bg1[x / a] : bh1[x / a];
                    if (g1[x] != expected) {
                        fprintf(stderr, "FAIL: famA split a=%d n=%d x=%d\n", a, n, x);
                        exit(1);
                    }
                    split_checks++;
                }

                if (n >= 3) {
                    for (int k = 0; k < N / a + 5; k++) {
                        if (bg1[k] != famA_g1_closed(n, k) || bh1[k] != famA_h1_closed(n, k)) {
                            fprintf(stderr, "FAIL: famA closed form a=%d n=%d k=%d\n", a, n, k);
                            exit(1);
                        }
                    }
                    if (g1[a * (6 * n + 4)] != 4) {
                        fprintf(stderr, "FAIL: famA threshold sharpness at a*(6n+4) for a=%d n=%d\n", a, n);
                        exit(1);
                    }
                    for (int x = thr; x <= X; x++) {
                        if (g1[x] >= 4 ||
                            g0[x] != rev_mex3(g0, s1, s2, s3, x) ||
                            g1[x] != fwd_mex3(g1, s1, s2, s3, x) ||
                            g1[x] != rev_mex4(g1, s1, s2, s3, x) ||
                            g1[x + period] != g1[x]) {
                            fprintf(stderr, "FAIL: famA conj3 property a=%d n=%d x=%d\n", a, n, x);
                            exit(1);
                        }
                    }
                    famA_cases++;
                } else if (n == 1) {
                    for (int k = 0; k < N / a + 5; k++) {
                        int eg = (k == 0) ? 0 : (k == 1) ? 2 : (k == 2) ? 1 : (k == 3) ? 4 : ((k + 3) % 4);
                        if (bg1[k] != eg || bh1[k] != famA_h1_closed(1, k)) {
                            fprintf(stderr, "FAIL: famA n=1 closed a=%d k=%d\n", a, k);
                            exit(1);
                        }
                    }
                    if (g1[3 * a] != 4) {
                        fprintf(stderr, "FAIL: famA n=1 at 3a a=%d\n", a);
                        exit(1);
                    }
                    for (int x = thr; x <= X; x++) {
                        if (g1[x] >= 4 ||
                            g0[x] != rev_mex3(g0, s1, s2, s3, x) ||
                            g1[x] != fwd_mex3(g1, s1, s2, s3, x) ||
                            g1[x] != rev_mex4(g1, s1, s2, s3, x) ||
                            g1[x + period] != g1[x]) {
                            fprintf(stderr, "FAIL: famA n=1 property a=%d x=%d\n", a, x);
                            exit(1);
                        }
                    }
                    famA_cases++;
                } else if (n == 2) {
                    int x = 18 * a;
                    if (x < a * 16 + 1 ||
                        g1[x] != 4 ||
                        fwd_mex3(g1, s1, s2, s3, x) != 0 ||
                        rev_mex4(g1, s1, s2, s3, x) != 3) {
                        fprintf(stderr, "FAIL: famA n=2 cex at a=%d\n", a);
                        exit(1);
                    }
                    cexA_cases++;
                }
                free(g0); free(g1); free(h1);
                free(bg0); free(bg1); free(bh1);
            }

            /* Family (b): {a, (2n+1)a, (2n+3)a} */
            {
                int s1 = a, s2 = (2 * n + 1) * a, s3 = (2 * n + 3) * a;
                int period = 2 * a;
                int thr = a * (2 * n + 3) + 1;
                int X = thr + 4 * period + s3 + 10;
                int N = X + s3 + period + 10;
                int *g0 = malloc((size_t)N * sizeof(int));
                int *g1 = malloc((size_t)N * sizeof(int));
                int *h1 = malloc((size_t)N * sizeof(int));
                int *bg0 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bg1 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bh1 = malloc((size_t)(N / a + 5) * sizeof(int));
                compute_pass_nim(s1, s2, s3, g0, g1, h1, N);
                compute_pass_nim(1, 2 * n + 1, 2 * n + 3, bg0, bg1, bh1, N / a + 5);

                for (int x = 0; x < N; x++) {
                    int expected = (x % a == 0) ? bg1[x / a] : bh1[x / a];
                    if (g1[x] != expected) {
                        fprintf(stderr, "FAIL: famB split a=%d n=%d x=%d\n", a, n, x);
                        exit(1);
                    }
                    split_checks++;
                }

                if (n >= 2) {
                    for (int k = 0; k < N / a + 5; k++) {
                        int eg = (k == 0) ? 0 : ((k == 1 || k == 2 * n + 1 || k == 2 * n + 3) ? 2 : ((k + 1) % 2));
                        int eh = (k + 1) % 2;
                        if (bg1[k] != eg || bh1[k] != eh) {
                            fprintf(stderr, "FAIL: famB closed a=%d n=%d k=%d\n", a, n, k);
                            exit(1);
                        }
                    }
                    for (int x = 0; x <= X; x++) {
                        if (g1[x] >= 4 || g0[x] != rev_mex3(g0, s1, s2, s3, x)) {
                            fprintf(stderr, "FAIL: famB <4/g0 rev a=%d n=%d x=%d\n", a, n, x);
                            exit(1);
                        }
                    }
                    for (int x = thr; x <= X; x++) {
                        if (g1[x] != fwd_mex3(g1, s1, s2, s3, x) ||
                            g1[x] != rev_mex4(g1, s1, s2, s3, x) ||
                            g1[x + period] != g1[x]) {
                            fprintf(stderr, "FAIL: famB conj3 property a=%d n=%d x=%d\n", a, n, x);
                            exit(1);
                        }
                    }
                    famB_cases++;
                } else if (n == 1) {
                    int x = 6 * a;
                    if (x < 5 * a + 1 || g1[x] != 1 || fwd_mex3(g1, s1, s2, s3, x) != 0) {
                        fprintf(stderr, "FAIL: famB n=1 cex a=%d\n", a);
                        exit(1);
                    }
                    cexB_cases++;
                }
                free(g0); free(g1); free(h1);
                free(bg0); free(bg1); free(bh1);
            }

            /* Family (iii)/(c): {a, (2n+1)a, (2n+5)a} */
            {
                int s1 = a, s2 = (2 * n + 1) * a, s3 = (2 * n + 5) * a;
                int period = 2 * a;
                int thr = a * (2 * n + 5) + 1;
                int X = thr + 4 * period + s3 + 10;
                int N = X + s3 + period + 10;
                int *g0 = malloc((size_t)N * sizeof(int));
                int *g1 = malloc((size_t)N * sizeof(int));
                int *h1 = malloc((size_t)N * sizeof(int));
                int *bg0 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bg1 = malloc((size_t)(N / a + 5) * sizeof(int));
                int *bh1 = malloc((size_t)(N / a + 5) * sizeof(int));
                compute_pass_nim(s1, s2, s3, g0, g1, h1, N);
                compute_pass_nim(1, 2 * n + 1, 2 * n + 5, bg0, bg1, bh1, N / a + 5);

                for (int x = 0; x < N; x++) {
                    int expected = (x % a == 0) ? bg1[x / a] : bh1[x / a];
                    if (g1[x] != expected) {
                        fprintf(stderr, "FAIL: famC split a=%d n=%d x=%d\n", a, n, x);
                        exit(1);
                    }
                    split_checks++;
                }

                if (n != 2) {
                    for (int k = 0; k < N / a + 5; k++) {
                        int eg = (k == 0) ? 0 : ((k == 1 || k == 2 * n + 1 || k == 2 * n + 5) ? 2 : ((k + 1) % 2));
                        int eh = (k + 1) % 2;
                        if (bg1[k] != eg || bh1[k] != eh) {
                            fprintf(stderr, "FAIL: famC closed a=%d n=%d k=%d\n", a, n, k);
                            exit(1);
                        }
                    }
                    for (int x = 0; x <= X; x++) {
                        if (g1[x] >= 4 || g0[x] != rev_mex3(g0, s1, s2, s3, x)) {
                            fprintf(stderr, "FAIL: famC <4/g0 rev a=%d n=%d x=%d\n", a, n, x);
                            exit(1);
                        }
                    }
                    for (int x = thr; x <= X; x++) {
                        if (g1[x] != fwd_mex3(g1, s1, s2, s3, x) ||
                            g1[x] != rev_mex4(g1, s1, s2, s3, x) ||
                            g1[x + period] != g1[x]) {
                            fprintf(stderr, "FAIL: famC conj3 property a=%d n=%d x=%d\n", a, n, x);
                            exit(1);
                        }
                    }
                    famC_cases++;
                } else {
                    int x = 10 * a;
                    if (x < 9 * a + 1 || g1[x] != 1 || fwd_mex3(g1, s1, s2, s3, x) != 0) {
                        fprintf(stderr, "FAIL: famC n=2 cex a=%d\n", a);
                        exit(1);
                    }
                    cexC_cases++;
                }
                free(g0); free(g1); free(h1);
                free(bg0); free(bg1); free(bh1);
            }
        }
    }

    printf("[CONJ 3] Pass-Nim families (1<=a<=6, 1<=n<=15): split checks=%lld\n", split_checks);
    printf("  Family (a) n!=2 PASS: %lld cases | n=2 cex PASS: %lld cases\n", famA_cases, cexA_cases);
    printf("  Family (b) n>=2 PASS: %lld cases | n=1 cex PASS: %lld cases\n", famB_cases, cexB_cases);
    printf("  Family (c) n!=2 PASS: %lld cases | n=2 cex PASS: %lld cases\n", famC_cases, cexC_cases);
}

int main(void) {
    verify_conjecture1();
    verify_conjecture2();
    verify_conjecture3();
    printf("ALL C VERIFICATION CHECKS PASSED WITH 0 FAILURES.\n");
    return 0;
}
