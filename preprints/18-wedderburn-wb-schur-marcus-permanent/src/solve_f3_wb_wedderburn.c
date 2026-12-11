/*
 * Track F3 Wave 8:
 * Exact (S_p x S_q) x C_2^r Wedderburn-Reduced Row-Orthogonal WB-Schur Solver
 * for m in {3, 4, 5}.
 *
 * Stage 1: Exact Young's Orthogonal Form irreps (lambda |- p, mu |- q) collapsing
 *          ordered (P, Q) indices to unordered reps U and multiplicity (a0, b0).
 * Stage 2: Exact local C_2^r orbit projection P_chi = (1/|A|) sum chi(a) T_a inside
 *          each tiny A-orbit of unordered reps u, yielding small blocks (~<= 92 for
 *          all 30 pairs of m=5 J={1,2,3,4}) while preserving A A^T = diag(cnt_o).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <dispatch/dispatch.h>
#include <Accelerate/Accelerate.h>

#define MAX_N 9
#define MAX_K 5

static long long fact[13];
static void init_fact(void) {
    fact[0] = 1;
    for (int i = 1; i <= 12; i++) fact[i] = fact[i - 1] * i;
}

/* ================= 1. YOUNG'S ORTHOGONAL FORM (S_0 .. S_5) ================= */

typedef struct {
    int n_parts;
    int part_dim[8];       /* d_lam <= 6 */
    int n_perms;           /* k! <= 120 */
    int perms[120][5];     /* perm[pi][i] in 0..k-1 */
    int inv_perm[120];
    int mul_perm[120][120];
    double *rep[8][120];   /* rep[lam][pi] is d_lam x d_lam row-major */
} SkReps;

static SkReps SK[6];

typedef struct {
    int k;
    int shape[5], n_rows;
    int syts[8][5];  /* row[v] for v=0..k-1? Store grid or (r,c) per value! */
    int syt_r[8][5], syt_c[8][5];
    int n_syts;
    int grid[5][5];
} SYTBuilder;

static void gen_syt_dfs(SYTBuilder *sb, int val, int row_fill[5]) {
    if (val == sb->k) {
        int idx = sb->n_syts++;
        for (int r = 0; r < sb->n_rows; r++) {
            for (int c = 0; c < sb->shape[r]; c++) {
                int v = sb->grid[r][c];
                sb->syt_r[idx][v] = r;
                sb->syt_c[idx][v] = c;
            }
        }
        return;
    }
    for (int r = 0; r < sb->n_rows; r++) {
        if (row_fill[r] < sb->shape[r] && (r == 0 || row_fill[r] < row_fill[r - 1])) {
            int c = row_fill[r];
            sb->grid[r][c] = val;
            row_fill[r]++;
            gen_syt_dfs(sb, val + 1, row_fill);
            row_fill[r]--;
        }
    }
}

static int perm_to_idx(int k, const int *p) {
    if (k <= 1) return 0;
    for (int idx = 0; idx < SK[k].n_perms; idx++) {
        int eq = 1;
        for (int i = 0; i < k; i++) if (SK[k].perms[idx][i] != p[i]) { eq = 0; break; }
        if (eq) return idx;
    }
    fprintf(stderr, "perm_to_idx failed k=%d\n", k); exit(1);
}

/* Non-nested partition helper */
static void gen_partitions(int k, int parts[8][5], int n_rows[8], int *np, int rem, int max_v, int row, int cur[5]) {
    if (rem == 0) {
        for (int r = 0; r < row; r++) parts[*np][r] = cur[r];
        n_rows[*np] = row; (*np)++; return;
    }
    for (int v = (rem < max_v ? rem : max_v); v >= 1; v--) {
        cur[row] = v;
        gen_partitions(k, parts, n_rows, np, rem - v, v, row + 1, cur);
    }
}

static void build_all_sk_reps(void) {
    for (int k = 0; k <= MAX_K; k++) {
        SkReps *sk = &SK[k];
        memset(sk, 0, sizeof(SkReps));
        sk->n_perms = (int)fact[k];
        int p[5] = {0, 1, 2, 3, 4}, pidx = 0;
        if (k > 0) {
            do {
                for (int i = 0; i < k; i++) sk->perms[pidx][i] = p[i];
                pidx++;
                int i = k - 2; while (i >= 0 && p[i] >= p[i + 1]) i--;
                if (i < 0) break;
                int j = k - 1; while (p[j] <= p[i]) j--;
                int t = p[i]; p[i] = p[j]; p[j] = t;
                for (int a = i + 1, b = k - 1; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
            } while (1);
        }
        for (int a = 0; a < sk->n_perms; a++) {
            int inv[5] = {0};
            for (int i = 0; i < k; i++) inv[sk->perms[a][i]] = i;
            sk->inv_perm[a] = (k <= 1) ? 0 : perm_to_idx(k, inv);
            for (int b = 0; b < sk->n_perms; b++) {
                int prod[5] = {0};
                for (int i = 0; i < k; i++) prod[i] = sk->perms[a][sk->perms[b][i]];
                sk->mul_perm[a][b] = (k <= 1) ? 0 : perm_to_idx(k, prod);
            }
        }
        if (k <= 1) {
            sk->n_parts = 1; sk->part_dim[0] = 1;
            sk->rep[0][0] = malloc(sizeof(double));
            sk->rep[0][0][0] = 1.0;
            continue;
        }
        int parts[8][5], n_rows[8], np = 0, cur[5];
        gen_partitions(k, parts, n_rows, &np, k, k, 0, cur);
        sk->n_parts = np;
        for (int l = 0; l < np; l++) {
            SYTBuilder sb = {0};
            sb.k = k; sb.n_rows = n_rows[l];
            for (int r = 0; r < sb.n_rows; r++) sb.shape[r] = parts[l][r];
            int rf[5] = {0};
            gen_syt_dfs(&sb, 0, rf);
            int d = sb.n_syts;
            sk->part_dim[l] = d;
            /* Build adjacent transpositions S_mat[0..k-2] */
            double *S_mat[4];
            for (int s = 0; s < k - 1; s++) {
                S_mat[s] = calloc((size_t)d * d, sizeof(double));
                for (int t = 0; t < d; t++) {
                    int r0 = sb.syt_r[t][s],   c0 = sb.syt_c[t][s];
                    int r1 = sb.syt_r[t][s+1], c1 = sb.syt_c[t][s+1];
                    int dist = (c1 - r1) - (c0 - r0);
                    if (dist == 1) {
                        S_mat[s][t * d + t] = 1.0;
                    } else if (dist == -1) {
                        S_mat[s][t * d + t] = -1.0;
                    } else {
                        /* Find swapped SYT t2 */
                        int t2 = -1;
                        for (int u = 0; u < d; u++) {
                            int ok = (sb.syt_r[u][s] == r1 && sb.syt_c[u][s] == c1 &&
                                      sb.syt_r[u][s+1] == r0 && sb.syt_c[u][s+1] == c0);
                            for (int v = 0; ok && v < k; v++) {
                                if (v != s && v != s + 1 && (sb.syt_r[u][v] != sb.syt_r[t][v] || sb.syt_c[u][v] != sb.syt_c[t][v]))
                                    ok = 0;
                            }
                            if (ok) { t2 = u; break; }
                        }
                        if (t2 < 0) { fprintf(stderr, "SYT swap missing\n"); exit(1); }
                        double inv_d = 1.0 / (double)dist;
                        double off_d = sqrt(1.0 - inv_d * inv_d);
                        S_mat[s][t * d + t] = inv_d;
                        S_mat[s][t * d + t2] = off_d;
                    }
                }
            }
            /* Compute rep[l][pi] by decomposing pi into s_{i} steps: pi = s_{i1} ... s_{im} */
            for (int pi = 0; pi < sk->n_perms; pi++) {
                double *M = calloc((size_t)d * d, sizeof(double));
                for (int a = 0; a < d; a++) M[a * d + a] = 1.0;
                int arr[5];
                for (int i = 0; i < k; i++) arr[i] = sk->perms[pi][i];
                /* Bubble sort swaps adjacent indices (i, i+1) -> right-multiplies by s_i;
                   if arr * s_{i1}...s_{im} = id, then arr = s_{im}...s_{i1} */
                int swaps[20], ns = 0;
                for (int pass = 0; pass < k; pass++) {
                    for (int i = 0; i < k - 1; i++) {
                        if (arr[i] > arr[i + 1]) {
                            int tmp = arr[i]; arr[i] = arr[i + 1]; arr[i + 1] = tmp;
                            swaps[ns++] = i;
                        }
                    }
                }
                for (int si = ns - 1; si >= 0; si--) {
                    int s = swaps[si];
                    double *N = calloc((size_t)d * d, sizeof(double));
                    for (int r = 0; r < d; r++)
                        for (int c = 0; c < d; c++)
                            for (int m = 0; m < d; m++)
                                N[r * d + c] += M[r * d + m] * S_mat[s][m * d + c];
                    free(M); M = N;
                }
                sk->rep[l][pi] = M;
            }
            for (int s = 0; s < k - 1; s++) free(S_mat[s]);
        }
    }
    /* Mandatory homomorphism + Peter-Weyl orthogonality self-test across k=0..5 */
    double max_hom = 0.0, max_pw = 0.0;
    for (int k = 0; k <= MAX_K; k++) {
        SkReps *sk = &SK[k];
        for (int l = 0; l < sk->n_parts; l++) {
            int d = sk->part_dim[l];
            for (int a = 0; a < sk->n_perms; a++) {
                for (int b = 0; b < sk->n_perms; b++) {
                    int ab = sk->mul_perm[a][b];
                    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
                        double s = 0.0;
                        for (int m = 0; m < d; m++) s += sk->rep[l][a][i*d+m] * sk->rep[l][b][m*d+j];
                        double err = fabs(s - sk->rep[l][ab][i*d+j]);
                        if (err > max_hom) max_hom = err;
                    }
                }
            }
        }
        for (int l1 = 0; l1 < sk->n_parts; l1++) {
            for (int l2 = 0; l2 < sk->n_parts; l2++) {
                int d1 = sk->part_dim[l1], d2 = sk->part_dim[l2];
                for (int a = 0; a < d1; a++) for (int c = 0; c < d1; c++) {
                    for (int b = 0; b < d2; b++) for (int e = 0; e < d2; e++) {
                        double s = 0.0;
                        for (int pi = 0; pi < sk->n_perms; pi++)
                            s += sk->rep[l1][pi][a*d1+c] * sk->rep[l2][pi][b*d2+e];
                        double exp = (l1 == l2 && a == b && c == e) ? ((double)sk->n_perms / (double)d1) : 0.0;
                        double err = fabs(s - exp);
                        if (err > max_pw) max_pw = err;
                    }
                }
            }
        }
    }
    if (max_hom > 1e-11 || max_pw > 1e-11) {
        fprintf(stderr, "FATAL YOF SELF-TEST FAILED: max_hom=%.3e max_pw=%.3e\n", max_hom, max_pw);
        exit(1);
    }
    printf("[YOF SELF-TEST PASS] k=0..5 homomorphism (%.2e) & Peter-Weyl orthogonality (%.2e) verified!\n", max_hom, max_pw);
}

/* ================= 2. ORBIT TABLE ================= */

static long long exact_c_of_matching(int m, const int *col) {
    int N = 2 * m - 1, edges = 0, block_map[5], used_cb = 0, hm_ok = 1;
    for (int i = 0; i < m; i++) block_map[i] = -1;
    for (int r = 0; r < N; r++) {
        int c = col[r]; if (c == 15) continue;
        edges++;
        if (hm_ok) {
            int rb = (r + 1) >> 1, cb = (c + 1) >> 1;
            if (block_map[rb] == -1) {
                if (used_cb & (1 << cb)) hm_ok = 0;
                else { block_map[rb] = cb; used_cb |= (1 << cb); }
            } else if (block_map[rb] != cb) hm_ok = 0;
        }
    }
    long long total_S = fact[2 * m - edges];
    if (!hm_ok) return total_S;
    int bf = 0; for (int i = 0; i < m; i++) if (block_map[i] != -1) bf++;
    return total_S - ((1LL << (m - bf)) * fact[m - bf]);
}

static int g_perm[768][MAX_N], g_tau[768], n_grp = 0;
static void build_grp(int m) {
    int k = m - 1, p_base[4] = {0, 1, 2, 3}; n_grp = 0;
    do {
        for (int bits = 0; bits < (1 << k); bits++) {
            for (int tau = 0; tau < 2; tau++) {
                g_perm[n_grp][0] = 0;
                for (int b = 0; b < k; b++) {
                    int pb = p_base[b], fl = (bits >> b) & 1;
                    g_perm[n_grp][1 + 2*b]     = 1 + 2*pb + fl;
                    g_perm[n_grp][1 + 2*b + 1] = 1 + 2*pb + (1 - fl);
                }
                g_tau[n_grp] = tau; n_grp++;
            }
        }
        int i = k - 2; while (i >= 0 && p_base[i] >= p_base[i + 1]) i--;
        if (i < 0) break;
        int j = k - 1; while (p_base[j] <= p_base[i]) j--;
        int t = p_base[i]; p_base[i] = p_base[j]; p_base[j] = t;
        for (int a = i + 1, b = k - 1; a < b; a++, b--) { t = p_base[a]; p_base[a] = p_base[b]; p_base[b] = t; }
    } while (1);
}

static inline uint64_t encodeN(const int *col, int N) {
    uint64_t c = 0;
    for (int r = 0; r < N; r++) c |= ((uint64_t)col[r]) << (4 * r);
    return c;
}
static inline uint64_t actN(int h, const int *col, int N) {
    int ncol[MAX_N]; for (int r = 0; r < N; r++) ncol[r] = 15;
    const int *gp = g_perm[h];
    if (!g_tau[h]) { for (int r = 0; r < N; r++) if (col[r] != 15) ncol[gp[r]] = gp[col[r]]; }
    else           { for (int r = 0; r < N; r++) if (col[r] != 15) ncol[gp[col[r]]] = gp[r]; }
    return encodeN(ncol, N);
}
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : (x > y);
}

typedef struct { int mask; uint64_t *keys; int32_t *vals; } OrbitMap;
typedef struct { int m, N, n_orb; double *c_orig, *c, c_scale, *cnt; uint64_t *rep_code; int *orb_sz; OrbitMap omap; } OrbitTable;

static void print_orbit_matching(const OrbitTable *ot, int oid) {
    uint64_t code = ot->rep_code[oid];
    int edges = 0;
    for (int r = 0; r < ot->N; r++) if (((code >> (4 * r)) & 15ULL) != 15ULL) edges++;
    printf("edges=%d sz=%d [", edges, ot->orb_sz[oid]);
    int first = 1;
    for (int r = 0; r < ot->N; r++) {
        int c = (int)((code >> (4 * r)) & 15ULL);
        if (c != 15) {
            if (!first) printf(" ");
            printf("(%d,%d)", r, c);
            first = 0;
        }
    }
    printf("]");
}

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27; x *= 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
static void omap_insert(OrbitMap *om, uint64_t key, int32_t val) {
    uint64_t idx = hash64(key) & (uint64_t)om->mask;
    while (om->vals[idx] >= 0) idx = (idx + 1) & (uint64_t)om->mask;
    om->keys[idx] = key; om->vals[idx] = val;
}
static int32_t omap_find(const OrbitTable *ot, const int *col) {
    uint64_t best = encodeN(col, ot->N);
    for (int h = 0; h < n_grp; h++) { uint64_t c2 = actN(h, col, ot->N); if (c2 < best) best = c2; }
    uint64_t idx = hash64(best) & (uint64_t)ot->omap.mask;
    while (ot->omap.vals[idx] >= 0) {
        if (ot->omap.keys[idx] == best) return ot->omap.vals[idx];
        idx = (idx + 1) & (uint64_t)ot->omap.mask;
    }
    fprintf(stderr, "FATAL: orbit not found\n"); exit(1);
}

typedef struct { OrbitTable *ot; int col[MAX_N], cap; double norm_sq; uint64_t orb_buf[768]; } BuildOTCtx;
static void dfs_ot(int r, int used, BuildOTCtx *ctx) {
    OrbitTable *ot = ctx->ot; int N = ot->N;
    if (r == N) {
        uint64_t code = encodeN(ctx->col, N);
        for (int h = 0; h < n_grp; h++) if (actN(h, ctx->col, N) < code) return;
        for (int h = 0; h < n_grp; h++) ctx->orb_buf[h] = actN(h, ctx->col, N);
        qsort(ctx->orb_buf, (size_t)n_grp, sizeof(uint64_t), cmp_u64);
        int sz = 1; for (int h = 1; h < n_grp; h++) if (ctx->orb_buf[h] != ctx->orb_buf[h - 1]) sz++;
        double tgt = (double)exact_c_of_matching(ot->m, ctx->col) * (double)sz;
        int oid = ot->n_orb++;
        ot->c_orig[oid] = tgt; ctx->norm_sq += tgt * tgt;
        ot->rep_code[oid] = code; ot->orb_sz[oid] = sz;
        omap_insert(&ot->omap, code, oid);
        return;
    }
    ctx->col[r] = 15; dfs_ot(r + 1, used, ctx);
    for (int c = 0; c < N; c++) if (!(used & (1 << c))) { ctx->col[r] = c; dfs_ot(r + 1, used | (1 << c), ctx); }
}

static OrbitTable *build_orbit_table(int m) {
    OrbitTable *ot = calloc(1, sizeof(OrbitTable));
    ot->m = m; ot->N = 2 * m - 1; build_grp(m);
    int cap = (m == 3) ? 256 : (m == 4 ? 4096 : 65536), hsz = cap * 2;
    ot->c_orig   = calloc((size_t)cap, sizeof(double));
    ot->c        = calloc((size_t)cap, sizeof(double));
    ot->cnt      = calloc((size_t)cap, sizeof(double));
    ot->rep_code = calloc((size_t)cap, sizeof(uint64_t));
    ot->orb_sz   = calloc((size_t)cap, sizeof(int));
    ot->omap.mask = hsz - 1;
    ot->omap.keys = malloc(sizeof(uint64_t) * (size_t)hsz);
    ot->omap.vals = malloc(sizeof(int32_t) * (size_t)hsz);
    for (int i = 0; i < hsz; i++) ot->omap.vals[i] = -1;
    BuildOTCtx ctx = { .ot = ot, .cap = cap, .norm_sq = 0.0 };
    dfs_ot(0, 0, &ctx);
    ot->c_scale = sqrt(ctx.norm_sq);
    for (int o = 0; o < ot->n_orb; o++) ot->c[o] = ot->c_orig[o] / ot->c_scale;
    printf("Built OrbitTable(m=%d): n_orb=%d, ||c||_2=%.3f\n", m, ot->n_orb, ot->c_scale);
    return ot;
}

/* ================= 3. WEDDERBURN BLOCK BUILDER ================= */

typedef struct {
    int p, q, J_mask, t;
    uint8_t j_idx[MAX_N], x_idx[MAX_N], P[MAX_N], Q[MAX_N]; /* P, Q strictly sorted ascending! */
    uint64_t key;
} UnordElem;

typedef struct {
    int dim, n_pairs;
    int32_t *orb_ids;
    double *weights;
    int *ij_off;
    double *X, *Y, *U, *Xp, *Z, *W;
    char tag[128];
} WedBlock;

typedef struct {
    int N, J_mask, p, q, J_sz, Jc_sz;
    int J_list[MAX_N], Jc_list[MAX_N];
    UnordElem *elems;
    int U, cap;
    int cP[5], cQ[5], cj[9], cx[9];
} UnordBuilder;

static inline uint64_t pack_unord_key(int p, int q, const int *P, const int *Q, int N, const int *pmap) {
    uint64_t mP = 0, mQ = 0, pm = 0;
    for (int i = 0; i < p; i++) mP |= (1ULL << P[i]);
    for (int i = 0; i < q; i++) mQ |= (1ULL << Q[i]);
    for (int v = 0; v < N; v++) pm = (pm << 4) | (uint64_t)(pmap[v] + 1);
    return (mP << 45) | (mQ << 36) | pm;
}

static void rec_upairs(UnordBuilder *ub, int j_pos, int ux, int t) {
    if (j_pos == ub->J_sz) {
        if (ub->U >= ub->cap) {
            ub->cap = ub->cap ? ub->cap * 2 : 128;
            ub->elems = realloc(ub->elems, sizeof(UnordElem) * (size_t)ub->cap);
        }
        UnordElem *e = &ub->elems[ub->U++];
        e->p = ub->p; e->q = ub->q; e->J_mask = ub->J_mask; e->t = t;
        int pmap[MAX_N]; for (int v = 0; v < ub->N; v++) pmap[v] = -1;
        for (int i = 0; i < ub->p; i++) e->P[i] = (uint8_t)ub->cP[i];
        for (int i = 0; i < ub->q; i++) e->Q[i] = (uint8_t)ub->cQ[i];
        for (int i = 0; i < t; i++) { e->j_idx[i] = (uint8_t)ub->cj[i]; e->x_idx[i] = (uint8_t)ub->cx[i]; pmap[ub->cj[i]] = ub->cx[i]; }
        e->key = pack_unord_key(ub->p, ub->q, ub->cP, ub->cQ, ub->N, pmap);
        return;
    }
    int j = ub->J_list[j_pos], inq = 0;
    for (int iq = 0; iq < ub->q; iq++) if (ub->cQ[iq] == j) { inq = 1; break; }
    if (inq) { rec_upairs(ub, j_pos + 1, ux, t); return; }
    rec_upairs(ub, j_pos + 1, ux, t);
    for (int ix = 0; ix < ub->Jc_sz; ix++) {
        int x = ub->Jc_list[ix];
        if (!(ux & (1 << x))) { ub->cj[t] = j; ub->cx[t] = x; rec_upairs(ub, j_pos + 1, ux | (1 << x), t + 1); }
    }
}

static void rec_uQ(UnordBuilder *ub, int depth, int start_ij) {
    if (depth == ub->q) {
        int ux = 0; for (int i = 0; i < ub->p; i++) ux |= (1 << ub->cP[i]);
        rec_upairs(ub, 0, ux, 0); return;
    }
    for (int ij = start_ij; ij < ub->J_sz; ij++) {
        ub->cQ[depth] = ub->J_list[ij];
        rec_uQ(ub, depth + 1, ij + 1);
    }
}

static void rec_uP(UnordBuilder *ub, int depth, int start_ix) {
    if (depth == ub->p) { rec_uQ(ub, 0, 0); return; }
    for (int ix = start_ix; ix < ub->Jc_sz; ix++) {
        ub->cP[depth] = ub->Jc_list[ix];
        rec_uP(ub, depth + 1, ix + 1);
    }
}

typedef struct { uint64_t key; int idx; } KIdx;
static int cmp_kidx(const void *a, const void *b) {
    uint64_t ka = ((const KIdx *)a)->key, kb = ((const KIdx *)b)->key;
    return (ka < kb) ? -1 : (ka > kb);
}

/* Apply a vertex-swap set (a in C_2^r) to sorted UnordElem -> sorted u' + sorting perms sigP, sigQ */
static void act_unord_c2(const UnordElem *src, int N, const int *vmap,
                         int *out_u, int *out_sigP, int *out_sigQ,
                         const KIdx *sorted, int U) {
    int P2[5], Q2[5], pmap[MAX_N];
    for (int v = 0; v < N; v++) pmap[v] = -1;
    for (int i = 0; i < src->p; i++) P2[i] = vmap[src->P[i]];
    for (int i = 0; i < src->q; i++) Q2[i] = vmap[src->Q[i]];
    for (int i = 0; i < src->t; i++) pmap[vmap[src->j_idx[i]]] = vmap[src->x_idx[i]];

    /* Sort P2, Q2 while recording permutation pi_P: newP[pi_P(k)] = vmap(src.P[k]),
       i.e. old k went to sorted position pos, wait! Let's verify exact formula:
       Basis element e_{(u, sigma_1)} has P_ordered[r] = u.P[sigma_1(r)].
       After applying vmap: vmap(u.P[sigma_1(r)]) = new_u.P[pi_P(sigma_1(r))],
       meaning new_u.P[pi_P(k)] = vmap(u.P[k])! */
    int Ps[5], Qs[5], ordP[5], ordQ[5];
    for (int i = 0; i < src->p; i++) { Ps[i] = P2[i]; ordP[i] = i; }
    for (int i = 0; i < src->p; i++) for (int j = i + 1; j < src->p; j++) {
        if (Ps[i] > Ps[j]) {
            int t = Ps[i]; Ps[i] = Ps[j]; Ps[j] = t;
            t = ordP[i]; ordP[i] = ordP[j]; ordP[j] = t;
        }
    }
    /* Now Ps[pos] = P2[ordP[pos]] -> P2[k] = Ps[inv_ordP[k]] -> pi_P[k] = inv_ordP[k] */
    int piP[5] = {0};
    for (int pos = 0; pos < src->p; pos++) piP[ordP[pos]] = pos;
    *out_sigP = (src->p <= 1) ? 0 : perm_to_idx(src->p, piP);

    for (int i = 0; i < src->q; i++) { Qs[i] = Q2[i]; ordQ[i] = i; }
    for (int i = 0; i < src->q; i++) for (int j = i + 1; j < src->q; j++) {
        if (Qs[i] > Qs[j]) {
            int t = Qs[i]; Qs[i] = Qs[j]; Qs[j] = t;
            t = ordQ[i]; ordQ[i] = ordQ[j]; ordQ[j] = t;
        }
    }
    int piQ[5] = {0};
    for (int pos = 0; pos < src->q; pos++) piQ[ordQ[pos]] = pos;
    *out_sigQ = (src->q <= 1) ? 0 : perm_to_idx(src->q, piQ);

    uint64_t key = pack_unord_key(src->p, src->q, Ps, Qs, N, pmap);
    KIdx kk = { .key = key, .idx = 0 };
    KIdx *f = bsearch(&kk, sorted, (size_t)U, sizeof(KIdx), cmp_kidx);
    if (!f) { fprintf(stderr, "FATAL: act_unord_c2 outside U\n"); exit(1); }
    *out_u = f->idx;
}

/* Precomputed E_o[u, (v, sig, eta)] for ALL (u_rep, v, sig, eta)? Wait: store as flat table per (u_rep, v)! */
static int32_t eval_unord_pair(const OrbitTable *ot, const UnordElem *a, const UnordElem *b,
                               const int *permP, const int *permQ) {
    int col[MAX_N];
    for (int r = 0; r < ot->N; r++) col[r] = 15;
    for (int i = 0; i < a->t; i++) col[a->x_idx[i]] = a->j_idx[i];
    for (int i = 0; i < b->t; i++) col[b->j_idx[i]] = b->x_idx[i];
    for (int k = 0; k < a->p; k++) col[a->P[k]] = b->P[permP[k]];
    for (int k = 0; k < a->q; k++) col[b->Q[permQ[k]]] = a->Q[k];
    return omap_find(ot, col);
}

/* LAPACK Scratch */
typedef struct {
    int max_dim, lwork_d, liwork_d, lwork_qr;
    double *work_d, *work_qr, *Z_copy, *V_pos;
    int *iwork_d;
    long long qr_fallbacks;
} Scratch;

static Scratch *init_scratch(int max_dim) {
    Scratch *sc = calloc(1, sizeof(Scratch));
    sc->max_dim = max_dim;
    sc->lwork_d = 1 + 6 * max_dim + 2 * max_dim * max_dim;
    sc->liwork_d = 3 + 5 * max_dim;
    double wk_q = 0.0; int lwork_q = -1, info = 0, n = max_dim;
    double *tZ = calloc((size_t)max_dim * max_dim, sizeof(double));
    double *tW = calloc((size_t)max_dim, sizeof(double));
    dsyev_((char *)"V", (char *)"U", &n, tZ, &n, tW, &wk_q, &lwork_q, &info);
    sc->lwork_qr = (info == 0 && wk_q > 3 * max_dim) ? (int)wk_q + 64 : 8 * max_dim;
    free(tZ); free(tW);
    sc->work_d = malloc(sizeof(double) * (size_t)sc->lwork_d);
    sc->iwork_d = malloc(sizeof(int) * (size_t)sc->liwork_d);
    sc->work_qr = malloc(sizeof(double) * (size_t)sc->lwork_qr);
    sc->Z_copy = malloc(sizeof(double) * (size_t)max_dim * max_dim);
    sc->V_pos = malloc(sizeof(double) * (size_t)max_dim * max_dim);
    return sc;
}

static void run_eig(const char *jobz, int n, double *Z, double *W, Scratch *sc, const char *ctx) {
    if (n <= 0 || n > sc->max_dim) {
        fprintf(stderr, "FATAL run_eig invalid dim (%s, n=%d, max_dim=%d)\n", ctx, n, sc->max_dim);
        exit(1);
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        double v = 0.5 * (Z[i * n + j] + Z[j * n + i]); Z[i * n + j] = Z[j * n + i] = v;
    }
    memcpy(sc->Z_copy, Z, sizeof(double) * (size_t)n * n);
    int info = 0, lw = 1 + 6 * n + 2 * n * n, liw = 3 + 5 * n;
    dsyevd_((char *)jobz, (char *)"U", &n, Z, &n, W, sc->work_d, &lw, sc->iwork_d, &liw, &info);
    if (info != 0) {
        memcpy(Z, sc->Z_copy, sizeof(double) * (size_t)n * n);
        int lw_qr = sc->lwork_qr, info2 = 0;
        dsyev_((char *)jobz, (char *)"U", &n, Z, &n, W, sc->work_qr, &lw_qr, &info2);
        sc->qr_fallbacks++;
        if (info2 != 0) { fprintf(stderr, "FATAL eig (%s, n=%d): %d/%d\n", ctx, n, info, info2); exit(1); }
    }
}

typedef struct {
    int orb_sz, n_loc;
    int members[16];     /* u index in ub.elems */
    int sigP_from_rep[16], sigQ_from_rep[16]; /* a * rep -> members[loc] */
    int act_loc[16][16]; /* action of a in A on loc index 0..orb_sz-1 -> loc' */
    int act_sigP[16][16], act_sigQ[16][16];
} UOrb;

static void build_wedderburn_signature(OrbitTable *ot, int m, int Jm, int p, int q,
                                       int max_raw_dim, int do_selftest,
                                       Scratch *eig_sc,
                                       WedBlock **out_blks, int *n_blks, int *cap_blks) {
    UnordBuilder ub = {0};
    ub.N = ot->N; ub.J_mask = Jm; ub.p = p; ub.q = q;
    for (int v = 0; v < ub.N; v++) {
        if ((Jm >> v) & 1) ub.J_list[ub.J_sz++] = v; else ub.Jc_list[ub.Jc_sz++] = v;
    }
    rec_uP(&ub, 0, 0);
    int U = ub.U;
    if (U == 0) { free(ub.elems); return; }
    int sp = SK[p].n_perms, sq = SK[q].n_perms;
    int D_raw = U * sp * sq;
    if (D_raw > max_raw_dim) { free(ub.elems); return; }

    /* Intact 2-block involutions in C_2^r */
    int inv_pairs[4][2], r = 0;
    for (int blk = 0; blk < m - 1; blk++) {
        int u = 1 + 2 * blk, v = 2 + 2 * blk;
        if (((Jm >> u) & 1) == ((Jm >> v) & 1)) { inv_pairs[r][0] = u; inv_pairs[r][1] = v; r++; }
    }
    int A_sz = 1 << r;

    KIdx *sorted = malloc(sizeof(KIdx) * (size_t)U);
    for (int i = 0; i < U; i++) { sorted[i].key = ub.elems[i].key; sorted[i].idx = i; }
    qsort(sorted, (size_t)U, sizeof(KIdx), cmp_kidx);
    for (int i = 1; i < U; i++) {
        if (sorted[i].key == sorted[i - 1].key) {
            fprintf(stderr, "FATAL duplicate UnordElem key (J=%x p=%d q=%d)\n", Jm, p, q);
            exit(1);
        }
    }

    int *u_act  = malloc(sizeof(int) * (size_t)U * (size_t)A_sz);
    int *u_sigP = malloc(sizeof(int) * (size_t)U * (size_t)A_sz);
    int *u_sigQ = malloc(sizeof(int) * (size_t)U * (size_t)A_sz);
    for (int a = 0; a < A_sz; a++) {
        int vmap[MAX_N]; for (int v = 0; v < ot->N; v++) vmap[v] = v;
        for (int b = 0; b < r; b++) if ((a >> b) & 1) {
            int t = vmap[inv_pairs[b][0]]; vmap[inv_pairs[b][0]] = vmap[inv_pairs[b][1]]; vmap[inv_pairs[b][1]] = t;
        }
        for (int u = 0; u < U; u++) {
            act_unord_c2(&ub.elems[u], ot->N, vmap,
                         &u_act[u * A_sz + a], &u_sigP[u * A_sz + a], &u_sigQ[u * A_sz + a],
                         sorted, U);
        }
    }
    free(sorted);

    /* Partition U into C_2^r orbits */
    int *vis = calloc((size_t)U, sizeof(int));
    int *u_to_uorb = malloc(sizeof(int) * (size_t)U);
    int *u_to_loc  = malloc(sizeof(int) * (size_t)U);
    UOrb *uorbs = malloc(sizeof(UOrb) * (size_t)U);
    int n_uorb = 0;
    for (int u = 0; u < U; u++) {
        if (vis[u]) continue;
        UOrb *uo = &uorbs[n_uorb];
        memset(uo, 0, sizeof(UOrb));
        for (int a = 0; a < A_sz; a++) {
            int v = u_act[u * A_sz + a];
            if (!vis[v]) {
                vis[v] = 1;
                int loc = uo->orb_sz++;
                uo->members[loc] = v;
                u_to_uorb[v] = n_uorb;
                u_to_loc[v] = loc;
            }
        }
        for (int loc = 0; loc < uo->orb_sz; loc++) {
            int x = uo->members[loc];
            for (int a = 0; a < A_sz; a++) {
                int y = u_act[x * A_sz + a];
                uo->act_loc[loc][a]  = u_to_loc[y];
                uo->act_sigP[loc][a] = u_sigP[x * A_sz + a];
                uo->act_sigQ[loc][a] = u_sigQ[x * A_sz + a];
            }
        }
        n_uorb++;
    }
    free(vis);

    /* Compute raw Frobenius norm if self-testing */
    double *raw_frob = do_selftest ? calloc((size_t)ot->n_orb, sizeof(double)) : NULL;
    double *red_frob = do_selftest ? calloc((size_t)ot->n_orb, sizeof(double)) : NULL;
    if (do_selftest) {
        for (int u = 0; u < U; u++) {
            for (int v = 0; v < U; v++) {
                for (int s = 0; s < sp; s++) for (int e = 0; e < sq; e++) {
                    int o = eval_unord_pair(ot, &ub.elems[u], &ub.elems[v], SK[p].perms[s], SK[q].perms[e]);
                    raw_frob[o] += (double)sp * (double)sq;
                }
            }
        }
    }

    /* Precompute E_o[(u_rep, id, id), (v, sig, eta)] for ALL n_uorb reps, all v in 0..U-1, all sig, eta! */
    int spq = sp * sq;
    int32_t *rep_orbs = malloc(sizeof(int32_t) * (size_t)n_uorb * (size_t)U * (size_t)spq);
    for (int uo = 0; uo < n_uorb; uo++) {
        int u0 = uorbs[uo].members[0];
        for (int v = 0; v < U; v++) {
            int32_t *dst = &rep_orbs[((size_t)uo * U + v) * spq];
            for (int s = 0; s < sp; s++) {
                for (int e = 0; e < sq; e++) {
                    dst[s * sq + e] = eval_unord_pair(ot, &ub.elems[u0], &ub.elems[v], SK[p].perms[s], SK[q].perms[e]);
                }
            }
        }
    }

    /* Loop over all (lambda |- p, mu |- q) pairs */
    for (int l = 0; l < SK[p].n_parts; l++) {
        for (int mu = 0; mu < SK[q].n_parts; mu++) {
            int dl = SK[p].part_dim[l], dm = SK[q].part_dim[mu], dlm = dl * dm;
            double lm_scale = sqrt((double)dlm);

            /* 1) Build local C_2^r eigenbases Q_chi inside EACH uorb (`<= 16 * dlm <= 96`) */
            /* Store col offsets & local eigenbasis per (chi, uorb) */
            int *chi_dim = calloc((size_t)A_sz, sizeof(int));
            int *uorb_k = calloc((size_t)A_sz * (size_t)n_uorb, sizeof(int));
            int *uorb_col_off = calloc((size_t)A_sz * (size_t)n_uorb, sizeof(int));
            double **uorb_Q = calloc((size_t)A_sz * (size_t)n_uorb, sizeof(double *));

            for (int uo = 0; uo < n_uorb; uo++) {
                int osz = uorbs[uo].orb_sz;
                int ldim = osz * dlm;
                double *P_mat = malloc(sizeof(double) * (size_t)ldim * (size_t)ldim);
                double *W_eig = malloc(sizeof(double) * (size_t)ldim);

                for (int chi = 0; chi < A_sz; chi++) {
                    memset(P_mat, 0, sizeof(double) * (size_t)ldim * (size_t)ldim);
                    for (int a = 0; a < A_sz; a++) {
                        double sgn = (__builtin_popcount((unsigned)(chi & a)) & 1) ? -1.0 : 1.0;
                        double fac = sgn / (double)A_sz;
                        for (int loc = 0; loc < osz; loc++) {
                            int loc2 = uorbs[uo].act_loc[loc][a];
                            int sP = uorbs[uo].act_sigP[loc][a];
                            int sQ = uorbs[uo].act_sigQ[loc][a];
                            const double *RP = SK[p].rep[l][sP];
                            const double *RQ = SK[q].rep[mu][sQ];
                            for (int a0 = 0; a0 < dl; a0++) for (int b0 = 0; b0 < dm; b0++) {
                                int col_i = loc * dlm + a0 * dm + b0;
                                for (int a1 = 0; a1 < dl; a1++) for (int b1 = 0; b1 < dm; b1++) {
                                    int row_i = loc2 * dlm + a1 * dm + b1;
                                    P_mat[row_i * ldim + col_i] += fac * RP[a1 * dl + a0] * RQ[b1 * dm + b0];
                                }
                            }
                        }
                    }
                    run_eig("V", ldim, P_mat, W_eig, eig_sc, "P_chi");
                    int cnt = 0;
                    for (int k = 0; k < ldim; k++) if (W_eig[k] > 0.5) cnt++;
                    uorb_k[chi * n_uorb + uo] = cnt;
                    uorb_col_off[chi * n_uorb + uo] = chi_dim[chi];
                    chi_dim[chi] += cnt;
                    if (cnt > 0) {
                        double *Qloc = malloc(sizeof(double) * (size_t)ldim * (size_t)cnt);
                        int ci = 0;
                        for (int k = 0; k < ldim; k++) {
                            if (W_eig[k] > 0.5) {
                                /* Column k in col-major LAPACK is P_mat + k*ldim */
                                memcpy(Qloc + (size_t)ci * ldim, P_mat + (size_t)k * ldim, sizeof(double) * (size_t)ldim);
                                ci++;
                            }
                        }
                        uorb_Q[chi * n_uorb + uo] = Qloc;
                    }
                }
                free(P_mat); free(W_eig);
            }

            /* Initialize WedBlock per non-empty chi */
            int *blk_idx_of_chi = malloc(sizeof(int) * (size_t)A_sz);
            int *blk_cap_p = calloc((size_t)A_sz, sizeof(int));
            for (int chi = 0; chi < A_sz; chi++) {
                int dk = chi_dim[chi];
                if (dk == 0) { blk_idx_of_chi[chi] = -1; continue; }
                if (*n_blks >= *cap_blks) {
                    *cap_blks = (*cap_blks) ? (*cap_blks * 2) : 512;
                    *out_blks = realloc(*out_blks, sizeof(WedBlock) * (size_t)(*cap_blks));
                }
                int bi = (*n_blks)++;
                blk_idx_of_chi[chi] = bi;
                WedBlock *wb = &(*out_blks)[bi];
                memset(wb, 0, sizeof(WedBlock));
                wb->dim = dk;
                snprintf(wb->tag, sizeof(wb->tag), "W_J%x_p%dq%d_l%dm%d_c%d", Jm, p, q, l, mu, chi);
                wb->ij_off = calloc((size_t)(dk * dk + 1), sizeof(int));
                blk_cap_p[chi] = dk * dk * 4 + 64;
                wb->orb_ids = malloc(sizeof(int32_t) * (size_t)blk_cap_p[chi]);
                wb->weights = malloc(sizeof(double) * (size_t)blk_cap_p[chi]);
                size_t d2 = (size_t)dk * (size_t)dk;
                wb->X  = calloc(d2, sizeof(double));
                wb->Y  = calloc(d2, sizeof(double));
                wb->U  = calloc(d2, sizeof(double));
                wb->Xp = calloc(d2, sizeof(double));
                wb->Z  = calloc(d2, sizeof(double));
                wb->W  = calloc((size_t)dk, sizeof(double));
            }

            /* Now iterate uorb_a in 0..n_uorb-1:
               Notice we compute E_tilde on (u0_a, all v) ONCE, then via T_a symmetry expand
               to all loc in uorb_a, conjugate by uorb_Q[chi, uoa]^T (...) uorb_Q[chi, uob]! */
            /* First allocate dense tile per (uob) for u0_a: U * dlm * dlm doubles!
               Wait: U <= 1460, dlm <= 18 -> U * dlm * dlm <= 1460*1*1 or 40*81 = 3,240 doubles = 25KB!! */
            double *E_row_u0 = calloc((size_t)U * (size_t)dlm * (size_t)dlm, sizeof(double));
            int *orb_seen = malloc(sizeof(int) * (size_t)ot->n_orb);
            for (int o = 0; o < ot->n_orb; o++) orb_seen[o] = -1;
            int *uob_seen = malloc(sizeof(int) * (size_t)n_uorb);
            for (int u = 0; u < n_uorb; u++) uob_seen[u] = -1;
            int *active_uobs = malloc(sizeof(int) * (size_t)n_uorb);
            int *v_seen = malloc(sizeof(int) * (size_t)U);
            for (int v = 0; v < U; v++) v_seen[v] = -1;
            int *active_vs = malloc(sizeof(int) * (size_t)U);

            /* Temporary buffers for local block conjugation */
            double *tmp_loc = malloc(sizeof(double) * 16ULL * (size_t)dlm * 16ULL * (size_t)dlm);
            double *tmp_half = malloc(sizeof(double) * 16ULL * (size_t)dlm * 16ULL * (size_t)dlm);
            double *tmp_res = malloc(sizeof(double) * 16ULL * (size_t)dlm * 16ULL * (size_t)dlm);

            /* Even simpler: for each uoa, collect which distinct orbits appear in row u0 of uoa across all v! */
            /* Since every (u0, v, sig, eta) determines ONE orbit id, collect all unique orbits in rep_orbs[uoa]! */
            /* Wait: in a single uoa, how many distinct orbits appear across all v? <= ot->n_orb!
               And if a is applied: E[(a*u0, a*v)] = E[(u0, v)] (same orbit set!!).
               WAIT — if we ONLY accumulate entries per (uoa, uob) and orbit o:
               Notice each nonzero entry in (u0_a, locb_0) contributes to ONLY the orbit o present there,
               and rotating by T_a touches ONLY orbits ALREADY in rep_orbs[uoa]! */
            /* Collect E[(u0_a, a0, b0), (v, a1, b1)] grouped by v and (o)!
               Better yet: for a fixed uoa, iterate ALL unique orbits o that appear in rep_orbs[uoa, *, *]:
               For small m=5 |J|=4, average unique orbits per uoa is small (~50-400)! Let's collect & verify! */
            int32_t *uoa_orbs = malloc(sizeof(int32_t) * (size_t)U * (size_t)spq);
            /* Accumulate dense (dk x dk) per chi? No, store sparse per (i, j) ONLY if appended inside (i, j) order?
               Wait: ij_off needs entries grouped by (i, j)! Wait: we loop (uoa, uob) -> each (uoa, uob) covers a DISJOINT
               rectangular subblock [off_a .. off_a + ka) x [off_b .. off_b + kb) of (dk x dk)!!
               Because (uoa, uob) subblocks PARTITION (dk x dk) cleanly, we process ONE subblock (uoa, uob) at a time
               and write directly into flat (i, j) slots after a final compact pass! */

            /* Temporary per-subblock list of entries for each chi */
            typedef struct { int i, j, orb; double w; } Trip;
            Trip **chi_trips = calloc((size_t)A_sz, sizeof(Trip *));
            int *chi_nt = calloc((size_t)A_sz, sizeof(int));
            int *chi_ct = calloc((size_t)A_sz, sizeof(int));

            for (int uoa = 0; uoa < n_uorb; uoa++) {
                int osza = uorbs[uoa].orb_sz;
                /* Gather unique orbits present in rep_orbs[uoa] */
                int n_uo = 0;
                const int32_t *ro_base = &rep_orbs[(size_t)uoa * U * spq];
                for (size_t idx = 0; idx < (size_t)U * spq; idx++) {
                    int o = ro_base[idx];
                    if (orb_seen[o] < 0) { orb_seen[o] = n_uo; uoa_orbs[n_uo++] = o; }
                }
                for (int k = 0; k < n_uo; k++) orb_seen[uoa_orbs[k]] = -1;

                /* Group (v, sig, eta) lists per present orbit o? Even faster: iterate over ALL (v, sig, eta)
                   ONLY ONCE per uoa and directly scatter into an array E_u0_all[n_uo * U * dlm * dlm]?
                   Check size of n_uo * U * dlm * dlm: at U=1460, n_uo <= 1995, 1460*1995 = 2.9M -> ~23MB!
                   Wait at m=5: n_orb = 28,976, U=1460, n_uo <= U*spq = 1460 -> 1460 * 1460 = 2.1M -> 17MB!!
                   Wait: n_uo * U * dlm * dlm at U=420, n_uo <= 5040, dlm=2 -> 5040*420*4 = 8.4M = 67MB!
                   AT MOST ~67 MB!! Let's double check max across ALL 30 (p, q) of m=5 |J|=4:
                   - (p=2, q=1): U=1360, spq=2, U*spq=2720, dlm=1 -> 2720 * 1360 * 1 = 3.7M doubles = 30MB!
                   - (p=3, q=2): U=420, spq=12, U*spq=5040, dlm=2 -> 5040 * 420 * 4 = 8.5M doubles = 68MB!
                   - (p=4, q=3): U=40, spq=144, U*spq=5760, dlm=9 -> 5760 * 40 * 81 = 18.6M doubles = 149MB!
                   WAIT — AND instead of multiplying by n_uo (`5760`), we can process `uoa_orbs` in CHUNKS of `CHUNK = 64` orbits at a time (or allocate `CHUNK * U * dlm * dlm` <= 2MB!!) —
                   ZERO RAM SPIKE (`< 2 MB` ALWAYS!) AND STILL ONLY ONE SCAN OVER `(v, sig, eta)` BY STORING `(v, sig, eta)` BUCKETED BY ORBIT!! */
                /* Bucket (v, sig, eta) entries by dense local orbit id 0..n_uo-1! */
                for (int k = 0; k < n_uo; k++) orb_seen[uoa_orbs[k]] = k;
                int *orb_cnt_e = calloc((size_t)n_uo, sizeof(int));
                for (size_t idx = 0; idx < (size_t)U * spq; idx++) orb_cnt_e[orb_seen[ro_base[idx]]]++;
                int *orb_off_e = malloc(sizeof(int) * (size_t)(n_uo + 1));
                orb_off_e[0] = 0;
                for (int k = 0; k < n_uo; k++) orb_off_e[k + 1] = orb_off_e[k] + orb_cnt_e[k];
                int *vse_v = malloc(sizeof(int) * (size_t)U * spq);
                int *vse_s = malloc(sizeof(int) * (size_t)U * spq);
                int *vse_e = malloc(sizeof(int) * (size_t)U * spq);
                memset(orb_cnt_e, 0, sizeof(int) * (size_t)n_uo);
                for (int v = 0; v < U; v++) {
                    const int32_t *rv = &ro_base[(size_t)v * spq];
                    for (int s = 0; s < sp; s++) for (int e = 0; e < sq; e++) {
                        int ko = orb_seen[rv[s * sq + e]];
                        int pos = orb_off_e[ko] + orb_cnt_e[ko]++;
                        vse_v[pos] = v; vse_s[pos] = s; vse_e[pos] = e;
                    }
                }
                for (int k = 0; k < n_uo; k++) orb_seen[uoa_orbs[k]] = -1;

                /* Now process each present orbit ko = 0..n_uo-1 (only touched v and active uobs!) */
                for (int ko = 0; ko < n_uo; ko++) {
                    int oid = uoa_orbs[ko];
                    int n_act_v = 0, n_act_uob = 0;
                    for (int pos = orb_off_e[ko]; pos < orb_off_e[ko + 1]; pos++) {
                        int v = vse_v[pos], s = vse_s[pos], e = vse_e[pos];
                        if (v_seen[v] < 0) {
                            v_seen[v] = 1;
                            active_vs[n_act_v++] = v;
                            int uob = u_to_uorb[v];
                            if (uob_seen[uob] < 0) { uob_seen[uob] = 1; active_uobs[n_act_uob++] = uob; }
                        }
                        int si = SK[p].inv_perm[s], ei = SK[q].inv_perm[e];
                        const double *RP = SK[p].rep[l][si];
                        const double *RQ = SK[q].rep[mu][ei];
                        double *dst = &E_row_u0[(size_t)v * dlm * dlm];
                        for (int a0 = 0; a0 < dl; a0++) for (int b0 = 0; b0 < dm; b0++) {
                            int r_i = a0 * dm + b0;
                            for (int a1 = 0; a1 < dl; a1++) {
                                double rv = lm_scale * RP[a0 * dl + a1];
                                for (int b1 = 0; b1 < dm; b1++) {
                                    dst[r_i * dlm + (a1 * dm + b1)] += rv * RQ[b0 * dm + b1];
                                }
                            }
                        }
                    }

                    /* Construct tiny (osza*dlm) x (oszb*dlm) block only for active uobs! */
                    for (int ai = 0; ai < n_act_uob; ai++) {
                        int uob = active_uobs[ai];
                        int oszb = uorbs[uob].orb_sz;
                        int da = osza * dlm, db = oszb * dlm;
                        /* Fill tmp_loc (da x db row-major) using C_2^r invariance:
                           For each loca in 0..osza-1, pick any a in A sending loca_0 -> loca:
                           E[(loca, c0), (locb, c1)] = (R_P(sa)*R_Q(sa))^T * E[(0, .), (a^{-1}*locb, .)] * (R_P(sb)*R_Q(sb))!
                           Wait: remember T_a * E * T_a^T = E -> E[a * x, y] = (T_a E T_a^T)[a * x, y] = (T_a E)[x, a^{-1} * y]!
                           Let's check T_a action cleanly:
                           T_a (u0, c0) = sum R(pi(a, u0))_{c0', c0} (a*u0, c0').
                           Because E commutes with T_a: <e_{a*x}, E e_y> = <T_a e_x', E e_y> = <e_x', T_a^T E e_y> = <e_x', E T_a^T e_y> = ...
                           Wait: pick `a` mapping rep_u0 -> members[loca].
                           Notice `T_a` maps `(rep_u0, R_{., .}(sigP))` to `(members[loca], .)`:
                           Specifically, let `sigP_a = u_sigP[u0 * A_sz + a]`, `sigQ_a = u_sigQ[u0 * A_sz + a]`:
                           In T_a |rep_u0, alpha> = sum_beta M(a, rep)_{beta, alpha} |loca, beta>.
                           Left-multiplying by M(a, rep)^T: |loca, gamma> = sum_alpha M(a, rep)_{gamma, alpha} T_a |rep_u0, alpha>!
                           Meanwhile for `y = (members[locb], delta)` in uob: `T_a^T |y>` applies `a` (since `a^{-1} = a`!) to `locb`:
                           `locb' = uorbs[uob].act_loc[locb][a]`, and `T_a^T` = `T_a` maps `|y>` to `sum_eta M(a, y)_{eta, delta} |locb', eta>`!
                           Therefore:
                           `<loca, gamma | E | locb, delta> = sum_{alpha, eta} M(a, rep)_{gamma, alpha} M(a, y)_{delta? eta!} <rep_u0, alpha | E | locb', eta>`!
                           Wait: check transpose on M(a, y):
                           `<T_a x, E y> = <x, T_a^T E y> = <x, E T_a^T y> = <x, E T_a y>` (because `a^2 = id` -> `T_a^T = T_a`!!).
                           And `T_a |locb, delta> = sum_eta M(a, y)_{eta, delta} |locb', eta>`!
                           So `<loca, gamma | E | locb, delta> = sum_{alpha, eta} M(a, rep)_{gamma, alpha} * <rep_u0, alpha | E | locb', eta> * M(a, y)_{eta, delta}`!! */
                        /* Note: if osza == 1, loca=0 uses a=0 (identity!) */
                        int any_nz = 0;
                        memset(tmp_loc, 0, sizeof(double) * (size_t)da * (size_t)db);
                        for (int loca = 0; loca < osza; loca++) {
                            /* Find a with uorbs[uoa].act_loc[0][a] == loca */
                            int a_chosen = 0;
                            while (uorbs[uoa].act_loc[0][a_chosen] != loca) a_chosen++;
                            int saP = uorbs[uoa].act_sigP[0][a_chosen];
                            int saQ = uorbs[uoa].act_sigQ[0][a_chosen];
                            const double *RaP = SK[p].rep[l][saP];
                            const double *RaQ = SK[q].rep[mu][saQ];
                            for (int locb = 0; locb < oszb; locb++) {
                                int locb2 = uorbs[uob].act_loc[locb][a_chosen];
                                int v2 = uorbs[uob].members[locb2];
                                const double *Eblk = &E_row_u0[(size_t)v2 * dlm * dlm];
                                int nz = 0;
                                for (int i = 0; i < dlm * dlm; i++) if (fabs(Eblk[i]) > 1e-13) { nz = 1; break; }
                                if (!nz) continue;
                                any_nz = 1;
                                int sbP = uorbs[uob].act_sigP[locb][a_chosen];
                                int sbQ = uorbs[uob].act_sigQ[locb][a_chosen];
                                const double *RbP = SK[p].rep[l][sbP];
                                const double *RbQ = SK[q].rep[mu][sbQ];
                                /* M_a * Eblk * M_b (both M_a and M_b are dlm x dlm) */
                                double Ma[36*36], Mb[36*36], tmp1[36*36];
                                for (int g = 0; g < dl; g++) for (int h = 0; h < dm; h++)
                                    for (int al = 0; al < dl; al++) for (int bt = 0; bt < dm; bt++)
                                        Ma[(g*dm+h)*dlm + (al*dm+bt)] = RaP[g*dl+al] * RaQ[h*dm+bt];
                                for (int et = 0; et < dl; et++) for (int th = 0; th < dm; th++)
                                    for (int dl_i = 0; dl_i < dl; dl_i++) for (int ep_i = 0; ep_i < dm; ep_i++)
                                        Mb[(et*dm+th)*dlm + (dl_i*dm+ep_i)] = RbP[et*dl+dl_i] * RbQ[th*dm+ep_i];
                                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, dlm, dlm, dlm, 1.0, Ma, dlm, Eblk, dlm, 0.0, tmp1, dlm);
                                /* Write directly into tmp_loc at row offset loca*dlm, col offset locb*dlm */
                                cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, dlm, dlm, dlm, 1.0, tmp1, dlm, Mb, dlm,
                                            0.0, tmp_loc + (size_t)(loca * dlm) * db + (size_t)(locb * dlm), db);
                            }
                        }
                        if (!any_nz) continue;

                        /* Project tmp_loc (da x db) onto EVERY non-empty chi in both uoa and uob! */
                        for (int chi = 0; chi < A_sz; chi++) {
                            int ka = uorb_k[chi * n_uorb + uoa];
                            int kb = uorb_k[chi * n_uorb + uob];
                            if (ka == 0 || kb == 0) continue;
                            const double *Qa = uorb_Q[chi * n_uorb + uoa]; /* col-major da x ka -> row-major transposed ka x da! */
                            const double *Qb = uorb_Q[chi * n_uorb + uob]; /* col-major db x kb -> in RowMajor, CblasTrans on Qb gives kb x db, NoTrans on Qb? Wait:
                               Col-major db x kb matrix stored in memory means row-major kb x db matrix!
                               So Qa (in memory: ka rows of length da) -> RowMajor NoTrans = Qa^T (ka x da)!
                               And Qb (in memory: kb rows of length db) -> RowMajor Trans = Qb (db x kb)! */
                            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, ka, db, da,
                                        1.0, Qa, da, tmp_loc, db, 0.0, tmp_half, db);
                            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, ka, kb, db,
                                        1.0, tmp_half, db, Qb, db, 0.0, tmp_res, kb);
                            int offa = uorb_col_off[chi * n_uorb + uoa];
                            int offb = uorb_col_off[chi * n_uorb + uob];
                            for (int ia = 0; ia < ka; ia++) {
                                for (int ib = 0; ib < kb; ib++) {
                                    double val = tmp_res[ia * kb + ib];
                                    if (fabs(val) > 1e-12) {
                                        if (chi_nt[chi] >= chi_ct[chi]) {
                                            chi_ct[chi] = chi_ct[chi] ? chi_ct[chi] * 2 : 1024;
                                            chi_trips[chi] = realloc(chi_trips[chi], sizeof(Trip) * (size_t)chi_ct[chi]);
                                        }
                                        chi_trips[chi][chi_nt[chi]++] = (Trip){ offa + ia, offb + ib, oid, val };
                                        if (do_selftest) red_frob[oid] += val * val;
                                    }
                                }
                            }
                        }
                    }
                    for (int vi = 0; vi < n_act_v; vi++) {
                        int v = active_vs[vi];
                        memset(&E_row_u0[(size_t)v * dlm * dlm], 0, sizeof(double) * (size_t)dlm * (size_t)dlm);
                        v_seen[v] = -1;
                    }
                    for (int ai = 0; ai < n_act_uob; ai++) uob_seen[active_uobs[ai]] = -1;
                }
                free(orb_cnt_e); free(orb_off_e); free(vse_v); free(vse_s); free(vse_e);
            }

            /* Finalize sparse ij_off storage for each WedBlock of (l, mu, chi) */
            for (int chi = 0; chi < A_sz; chi++) {
                int bi = blk_idx_of_chi[chi];
                if (bi < 0) continue;
                WedBlock *wb = &(*out_blks)[bi];
                int dk = wb->dim, nt = chi_nt[chi];
                Trip *tr = chi_trips[chi];
                /* Count per flat k = i*dk + j */
                int n2 = dk * dk;
                int *cnt_k = calloc((size_t)n2, sizeof(int));
                for (int t = 0; t < nt; t++) cnt_k[tr[t].i * dk + tr[t].j]++;
                wb->ij_off[0] = 0;
                for (int k = 0; k < n2; k++) wb->ij_off[k + 1] = wb->ij_off[k] + cnt_k[k];
                if (nt > blk_cap_p[chi]) {
                    wb->orb_ids = realloc(wb->orb_ids, sizeof(int32_t) * (size_t)nt);
                    wb->weights = realloc(wb->weights, sizeof(double) * (size_t)nt);
                }
                memset(cnt_k, 0, sizeof(int) * (size_t)n2);
                for (int t = 0; t < nt; t++) {
                    int fk = tr[t].i * dk + tr[t].j;
                    int pos = wb->ij_off[fk] + cnt_k[fk]++;
                    wb->orb_ids[pos] = tr[t].orb;
                    wb->weights[pos] = tr[t].w;
                    ot->cnt[tr[t].orb] += tr[t].w * tr[t].w;
                }
                wb->n_pairs = nt;
                free(cnt_k);
                free(tr);
            }

            free(chi_trips); free(chi_nt); free(chi_ct);
            free(uoa_orbs); free(orb_seen); free(uob_seen); free(active_uobs); free(v_seen); free(active_vs); free(E_row_u0);
            free(tmp_loc); free(tmp_half); free(tmp_res);
            free(blk_idx_of_chi); free(blk_cap_p);
            for (int k = 0; k < A_sz * n_uorb; k++) free(uorb_Q[k]);
            free(uorb_Q); free(uorb_k); free(uorb_col_off); free(chi_dim);
        }
    }

    if (do_selftest) {
        double max_frob_err = 0.0;
        for (int o = 0; o < ot->n_orb; o++) {
            double err = fabs(raw_frob[o] - red_frob[o]) / (1.0 + raw_frob[o]);
            if (err > max_frob_err) max_frob_err = err;
        }
        if (max_frob_err > 1e-8) {
            fprintf(stderr, "WEDDERBURN FROBENIUS SELF-TEST FAILED on J%x p=%d q=%d: rel_err=%.3e\n",
                    Jm, p, q, max_frob_err);
            for (int o = 0; o < ot->n_orb && o < 5; o++)
                fprintf(stderr, "  orb %d: raw=%.3f red=%.3f\n", o, raw_frob[o], red_frob[o]);
            exit(1);
        }
        free(raw_frob); free(red_frob);
    }

    free(rep_orbs); free(uorbs); free(u_to_uorb); free(u_to_loc);
    free(u_act); free(u_sigP); free(u_sigQ); free(ub.elems);
}

static void proj_psd(WedBlock *wb, Scratch *sc) {
    int n = wb->dim;
    run_eig("V", n, wb->Z, wb->W, sc, wb->tag);
    int pos = 0;
    for (int k = 0; k < n; k++) {
        double lam = wb->W[k];
        if (lam > 0.0) {
            double sl = sqrt(lam);
            const double *src = wb->Z + (size_t)k * n;
            double *dst = sc->V_pos + (size_t)pos * n;
            for (int i = 0; i < n; i++) dst[i] = sl * src[i];
            pos++;
        }
    }
    if (pos == 0) memset(wb->Y, 0, sizeof(double) * (size_t)n * n);
    else {
        cblas_dsyrk(CblasColMajor, CblasUpper, CblasNoTrans, n, pos, 1.0, sc->V_pos, n, 0.0, wb->Y, n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) wb->Y[j + (size_t)i * n] = wb->Y[i + (size_t)j * n];
    }
}

typedef struct { int orb; double w; } SVPair;
static int cmp_svpair(const void *a, const void *b) {
    int oa = ((const SVPair *)a)->orb, ob = ((const SVPair *)b)->orb;
    return (oa < ob) ? -1 : (oa > ob);
}

static void export_sdp_file(const char *path, const OrbitTable *ot, const WedBlock *blks, int n_blks) {
    FILE *fp = fopen(path, "wb");
    if (!fp) { fprintf(stderr, "FATAL cannot open export_sdp: %s\n", path); exit(1); }
    int32_t m_out = (int32_t)ot->m, no_out = (int32_t)ot->n_orb, nb_out = (int32_t)n_blks;
    fwrite(&m_out, sizeof(int32_t), 1, fp);
    fwrite(&no_out, sizeof(int32_t), 1, fp);
    fwrite(&nb_out, sizeof(int32_t), 1, fp);
    fwrite(&ot->c_scale, sizeof(double), 1, fp);
    fwrite(ot->c_orig, sizeof(double), (size_t)ot->n_orb, fp);
    fwrite(ot->c, sizeof(double), (size_t)ot->n_orb, fp);
    fwrite(ot->cnt, sizeof(double), (size_t)ot->n_orb, fp);

    double *svec_frob = calloc((size_t)ot->n_orb, sizeof(double));
    long long total_nnz = 0;
    const double inv_sqrt2 = 1.0 / sqrt(2.0);
    int cap_p = 256;
    SVPair *tmp = malloc(sizeof(SVPair) * (size_t)cap_p);
    int cap_out = 4096;
    int32_t *out_sidx = malloc(sizeof(int32_t) * (size_t)cap_out);
    int32_t *out_orb = malloc(sizeof(int32_t) * (size_t)cap_out);
    double *out_val = malloc(sizeof(double) * (size_t)cap_out);

    for (int b = 0; b < n_blks; b++) {
        const WedBlock *wb = &blks[b];
        int32_t dim = (int32_t)wb->dim;
        int nnz_b = 0;
        for (int j = 0; j < dim; j++) {
            for (int i = j; i < dim; i++) {
                int svec_idx = j * dim - (j * (j - 1)) / 2 + (i - j);
                int fk_ij = i * dim + j, fk_ji = j * dim + i;
                int np = 0;
                int c1 = wb->ij_off[fk_ij + 1] - wb->ij_off[fk_ij];
                int c2 = (i > j) ? (wb->ij_off[fk_ji + 1] - wb->ij_off[fk_ji]) : 0;
                if (c1 + c2 == 0) continue;
                if (c1 + c2 > cap_p) {
                    cap_p = c1 + c2 + 64;
                    tmp = realloc(tmp, sizeof(SVPair) * (size_t)cap_p);
                }
                double fac = (i == j) ? 1.0 : inv_sqrt2;
                for (int pp = wb->ij_off[fk_ij]; pp < wb->ij_off[fk_ij + 1]; pp++) {
                    tmp[np++] = (SVPair){ wb->orb_ids[pp], wb->weights[pp] * fac };
                }
                if (i > j) {
                    for (int pp = wb->ij_off[fk_ji]; pp < wb->ij_off[fk_ji + 1]; pp++) {
                        tmp[np++] = (SVPair){ wb->orb_ids[pp], wb->weights[pp] * fac };
                    }
                }
                qsort(tmp, (size_t)np, sizeof(SVPair), cmp_svpair);
                int k = 0;
                while (k < np) {
                    int oid = tmp[k].orb;
                    double wsum = tmp[k].w;
                    k++;
                    while (k < np && tmp[k].orb == oid) { wsum += tmp[k].w; k++; }
                    if (fabs(wsum) > 1e-13) {
                        if (nnz_b >= cap_out) {
                            cap_out *= 2;
                            out_sidx = realloc(out_sidx, sizeof(int32_t) * (size_t)cap_out);
                            out_orb = realloc(out_orb, sizeof(int32_t) * (size_t)cap_out);
                            out_val = realloc(out_val, sizeof(double) * (size_t)cap_out);
                        }
                        out_sidx[nnz_b] = (int32_t)svec_idx;
                        out_orb[nnz_b] = (int32_t)oid;
                        out_val[nnz_b] = wsum;
                        svec_frob[oid] += wsum * wsum;
                        nnz_b++;
                    }
                }
            }
        }
        int32_t nnz_out = (int32_t)nnz_b;
        fwrite(&dim, sizeof(int32_t), 1, fp);
        fwrite(&nnz_out, sizeof(int32_t), 1, fp);
        if (nnz_b > 0) {
            fwrite(out_sidx, sizeof(int32_t), (size_t)nnz_b, fp);
            fwrite(out_orb, sizeof(int32_t), (size_t)nnz_b, fp);
            fwrite(out_val, sizeof(double), (size_t)nnz_b, fp);
        }
        total_nnz += nnz_b;
    }
    fclose(fp);
    double max_err = 0.0;
    for (int o = 0; o < ot->n_orb; o++) {
        double err = fabs(svec_frob[o] - ot->cnt[o]) / (1.0 + ot->cnt[o]);
        if (err > max_err) max_err = err;
    }
    if (max_err > 1e-8) {
        fprintf(stderr, "FATAL export_sdp Frobenius mismatch (max_rel_err=%.3e)\n", max_err);
        exit(1);
    }
    printf("Exported SDP: %s (m=%d, n_orb=%d, blks=%d, svec_nnz=%lld, svec_frob_err=%.2e)\n",
           path, ot->m, ot->n_orb, n_blks, total_nnz, max_err);
    free(svec_frob); free(tmp); free(out_sidx); free(out_orb); free(out_val);
}

static void run_dual_audit(const char *label, const OrbitTable *ot, WedBlock *blks, int n_blks,
                           int mode, const double *U_init, const size_t *u_off,
                           int n_thr, Scratch **sc_pool, double **lhs_pool, dispatch_queue_t dq) {
    double *dnorm_t = calloc((size_t)n_thr, sizeof(double));
    dispatch_apply((size_t)n_thr, dq, ^(size_t t) {
        int b0 = (int)((t * (size_t)n_blks) / (size_t)n_thr);
        int b1 = (int)(((t + 1) * (size_t)n_blks) / (size_t)n_thr);
        double *lt = lhs_pool[t];
        memset(lt, 0, sizeof(double) * (size_t)ot->n_orb);
        double d2 = 0.0;
        for (int b = b0; b < b1; b++) {
            WedBlock *wb = &blks[b];
            int n = wb->dim, n2 = n * n;
            const double *u0 = U_init ? (U_init + u_off[b]) : NULL;
            for (int k = 0; k < n2; k++) {
                double dv = 0.0;
                if (mode == 0) dv = wb->Y[k] - wb->X[k];
                else if (mode == 1) dv = -wb->U[k];
                else dv = -(wb->U[k] - (u0 ? u0[k] : 0.0));
                d2 += dv * dv;
                for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) lt[wb->orb_ids[pp]] += wb->weights[pp] * dv;
            }
        }
        dnorm_t[t] = d2;
    });
    double dnorm_sq = 0.0;
    for (int t = 0; t < n_thr; t++) dnorm_sq += dnorm_t[t];
    double dnorm = sqrt(dnorm_sq);

    double *y_vec = calloc((size_t)ot->n_orb, sizeof(double));
    double ay_sq = 0.0, yn_sq = 0.0, yc = 0.0;
    for (int o = 0; o < ot->n_orb; o++) {
        double s = 0.0; for (int t = 0; t < n_thr; t++) s += lhs_pool[t][o];
        if (ot->cnt[o] > 1e-12) {
            double yo = s / ot->cnt[o];
            y_vec[o] = yo;
            ay_sq += ot->cnt[o] * yo * yo;
            yn_sq += yo * yo;
            yc += yo * ot->c[o];
        }
    }
    double yn = sqrt(yn_sq);
    double cos_range = (dnorm > 1e-30) ? (sqrt(ay_sq) / dnorm) : 0.0;
    if (yn > 1e-30) { for (int o = 0; o < ot->n_orb; o++) y_vec[o] /= yn; yc /= yn; }

    double *min_p = calloc((size_t)n_thr, sizeof(double));
    double *min_m = calloc((size_t)n_thr, sizeof(double));
    dispatch_apply((size_t)n_thr, dq, ^(size_t t) {
        int b0 = (int)((t * (size_t)n_blks) / (size_t)n_thr);
        int b1 = (int)(((t + 1) * (size_t)n_blks) / (size_t)n_thr);
        double mp = 1e30, mm = 1e30;
        Scratch *sct = sc_pool[t];
        for (int b = b0; b < b1; b++) {
            WedBlock *wb = &blks[b]; int n = wb->dim, n2 = n * n;
            double *tZ = malloc(sizeof(double) * (size_t)n2), *tW = malloc(sizeof(double) * (size_t)n);
            for (int k = 0; k < n2; k++) {
                double s = 0.0;
                for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) s += wb->weights[pp] * y_vec[wb->orb_ids[pp]];
                tZ[k] = s;
            }
            run_eig("N", n, tZ, tW, sct, "dual_audit");
            if (tW[0] < mp) mp = tW[0];
            if (-tW[n - 1] < mm) mm = -tW[n - 1];
            free(tZ); free(tW);
        }
        min_p[t] = mp; min_m[t] = mm;
    });
    double gp = 1e30, gm = 1e30;
    for (int t = 0; t < n_thr; t++) {
        if (min_p[t] < gp) gp = min_p[t];
        if (min_m[t] < gm) gm = min_m[t];
    }
    printf("  DualAudit %-10s | ||D||=%.3e cos_range=%.4f | (+y): <y,c>=%+.4e min_eig=%+.4e | (-y): <y,c>=%+.4e min_eig=%+.4e\n",
           label, dnorm, cos_range, yc, gp, -yc, gm);
    free(dnorm_t); free(y_vec); free(min_p); free(min_m);
}

int main(int argc, char **argv) {
    setenv("VECLIB_MAXIMUM_THREADS", "1", 1);
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <m in {3,4,5}> <max_raw_dim> <max_iters> [nb_mask=0] [max_pq=9] [J4_only=0] [nb_max_raw=max_raw_dim] [save_ckpt] [load_ckpt] [export_sdp]\n", argv[0]);
        return 1;
    }
    int m = atoi(argv[1]);
    int max_raw_dim = atoi(argv[2]);
    int max_iters = atoi(argv[3]);
    int nb_mask = (argc >= 5) ? atoi(argv[4]) : 0;
    int max_pq = (argc >= 6) ? atoi(argv[5]) : 9;
    int j4_only = (argc >= 7) ? atoi(argv[6]) : 0;
    int nb_max_raw = (argc >= 8) ? atoi(argv[7]) : max_raw_dim;
    const char *save_path = (argc >= 9 && argv[8][0] != '-') ? argv[8] : NULL;
    const char *load_path = (argc >= 10 && argv[9][0] != '-') ? argv[9] : NULL;
    const char *export_path = (argc >= 11 && argv[10][0] != '-') ? argv[10] : NULL;

    init_fact();
    build_all_sk_reps();
    OrbitTable *ot = build_orbit_table(m);

    int J_masks[24], n_J = 0;
    if (m == 3) {
        J_masks[n_J++] = 0; J_masks[n_J++] = 1; J_masks[n_J++] = (1<<1)|(1<<2);
    } else if (m == 4) {
        J_masks[n_J++] = 0; J_masks[n_J++] = 1; J_masks[n_J++] = (1<<1)|(1<<2); J_masks[n_J++] = 1|(1<<1)|(1<<2);
        if (nb_mask & 1) J_masks[n_J++] = (1<<1);
        if (nb_mask & 2) J_masks[n_J++] = 1|(1<<1);
        if (nb_mask & 4) J_masks[n_J++] = (1<<1)|(1<<3);
        if (nb_mask & 8) J_masks[n_J++] = 1|(1<<1)|(1<<3);
        if (nb_mask & 16) J_masks[n_J++] = (1<<1)|(1<<2)|(1<<3);
        if (nb_mask & 32) J_masks[n_J++] = (1<<1)|(1<<3)|(1<<5);
    } else { /* m == 5 */
        J_masks[n_J++] = (1<<1)|(1<<2)|(1<<3)|(1<<4); /* {1,2,3,4} */
        if (j4_only == 0) {
            J_masks[n_J++] = 0; J_masks[n_J++] = 1; J_masks[n_J++] = (1<<1)|(1<<2);
            J_masks[n_J++] = 1|(1<<1)|(1<<2);
        }
        if (j4_only == 0 || j4_only == 2) {
            if (nb_mask & 1)   J_masks[n_J++] = (1<<1);
            if (nb_mask & 2)   J_masks[n_J++] = 1|(1<<1);
            if (nb_mask & 4)   J_masks[n_J++] = (1<<1)|(1<<3);
            if (nb_mask & 8)   J_masks[n_J++] = 1|(1<<1)|(1<<3);
            if (nb_mask & 16)  J_masks[n_J++] = (1<<1)|(1<<2)|(1<<3);
            if (nb_mask & 32)  J_masks[n_J++] = (1<<1)|(1<<3)|(1<<5);
            if (nb_mask & 64)  J_masks[n_J++] = 1|(1<<1)|(1<<2)|(1<<3); /* {0,1,2,3} */
            if (nb_mask & 128) J_masks[n_J++] = (1<<1)|(1<<2)|(1<<3)|(1<<5); /* {1,2,3,5} */
        }
    }

    Scratch *eig_sc = init_scratch(512);
    WedBlock *blks = NULL; int n_blks = 0, cap_blks = 0;
    for (int ji = 0; ji < n_J; ji++) {
        int Jm = J_masks[ji], J_sz = __builtin_popcount((unsigned)Jm), Jc_sz = ot->N - J_sz;
        int cap_dim = (m == 5 && ji > 0) ? nb_max_raw : max_raw_dim;
        for (int p = 0; p <= Jc_sz; p++) {
            for (int q = 0; q <= J_sz; q++) {
                if (p + q > max_pq || p > MAX_K || q > MAX_K) continue;
                int stest = (m <= 4) ? 1 : 0;
                build_wedderburn_signature(ot, m, Jm, p, q, cap_dim, stest, eig_sc, &blks, &n_blks, &cap_blks);
            }
        }
    }
    if (m <= 4) printf("[FROBENIUS SELF-TEST PASS] All Wedderburn blocks match raw ||E_o||_F^2!\n");

    int max_red_dim = 1, unreached_nz = 0;
    long long red_vars = 0, sparse_pairs = 0;
    for (int b = 0; b < n_blks; b++) {
        if (blks[b].dim > max_red_dim) max_red_dim = blks[b].dim;
        red_vars += (long long)blks[b].dim * blks[b].dim;
        sparse_pairs += blks[b].n_pairs;
    }
    for (int o = 0; o < ot->n_orb; o++) if (ot->cnt[o] < 1e-12 && fabs(ot->c_orig[o]) > 1e-12) unreached_nz++;
    printf("Wedderburn system: blocks=%d, max_red_dim=%d, red_vars=%lld, sparse_pairs=%lld, unreachable_nonzero=%d\n",
           n_blks, max_red_dim, red_vars, sparse_pairs, unreached_nz);

    if (export_path && unreached_nz == 0) export_sdp_file(export_path, ot, blks, n_blks);

    if (unreached_nz > 0 || max_iters == 0) {
        if (unreached_nz > 0) printf("STATUS: IMMEDIATELY_INFEASIBLE (%d unreachable nonzero orbits)\n", unreached_nz);
        return 0;
    }

    if (load_path) {
        FILE *fp = fopen(load_path, "rb");
        if (!fp) { fprintf(stderr, "FATAL cannot open load_ckpt: %s\n", load_path); return 1; }
        int32_t m_in = 0, n_blks_in = 0; int64_t rv_in = 0;
        if (fread(&m_in, sizeof(int32_t), 1, fp) != 1 ||
            fread(&n_blks_in, sizeof(int32_t), 1, fp) != 1 ||
            fread(&rv_in, sizeof(int64_t), 1, fp) != 1 ||
            m_in != m || n_blks_in != n_blks || rv_in != (int64_t)red_vars) {
            fprintf(stderr, "FATAL checkpoint header mismatch (%s): got m=%d blks=%d rv=%lld, exp m=%d blks=%d rv=%lld\n",
                    load_path, m_in, n_blks_in, (long long)rv_in, m, n_blks, (long long)red_vars);
            fclose(fp); return 1;
        }
        for (int b = 0; b < n_blks; b++) {
            int32_t dim_in = 0;
            size_t d2 = (size_t)blks[b].dim * (size_t)blks[b].dim;
            if (fread(&dim_in, sizeof(int32_t), 1, fp) != 1 || dim_in != blks[b].dim ||
                fread(blks[b].X, sizeof(double), d2, fp) != d2 ||
                fread(blks[b].Y, sizeof(double), d2, fp) != d2 ||
                fread(blks[b].U, sizeof(double), d2, fp) != d2) {
                fprintf(stderr, "FATAL checkpoint block %d read mismatch (%s)\n", b, load_path);
                fclose(fp); return 1;
            }
        }
        fclose(fp);
        printf("Loaded checkpoint: %s (m=%d, blks=%d, red_vars=%lld)\n", load_path, m, n_blks, red_vars);
    }

    size_t *u_off = malloc(sizeof(size_t) * (size_t)n_blks);
    double *U_init = malloc(sizeof(double) * (size_t)red_vars);
    size_t cur_uoff = 0;
    for (int b = 0; b < n_blks; b++) {
        size_t d2 = (size_t)blks[b].dim * (size_t)blks[b].dim;
        u_off[b] = cur_uoff;
        memcpy(U_init + cur_uoff, blks[b].U, sizeof(double) * d2);
        cur_uoff += d2;
    }

    const int n_thr = (n_blks >= 64) ? 8 : 1;
    Scratch **sc_pool = calloc((size_t)n_thr, sizeof(Scratch *));
    double **lhs_pool = calloc((size_t)n_thr, sizeof(double *));
    for (int t = 0; t < n_thr; t++) {
        sc_pool[t] = init_scratch(max_red_dim);
        lhs_pool[t] = calloc((size_t)ot->n_orb, sizeof(double));
    }
    double *prim_t = calloc((size_t)n_thr, sizeof(double));
    double *dual_t = calloc((size_t)n_thr, sizeof(double));
    double *unorm_t = calloc((size_t)n_thr, sizeof(double));
    double *min_eig_t = calloc((size_t)n_thr, sizeof(double));
    double *lhs = calloc((size_t)ot->n_orb, sizeof(double));
    double *diff = calloc((size_t)ot->n_orb, sizeof(double));
    const double alpha = 1.6;
    const int log_every = (max_iters >= 4000) ? 500 : 250;
    int converged = 0, it_done = 0;
    double final_res = 1e30, final_mineig = -1e30, final_max_abs = 1e30;
    long long total_qr = 0;
    struct timespec t_start, t_now;
    clock_gettime(CLOCK_MONOTONIC, &t_start);
    dispatch_queue_t dq = dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0);

    for (int it = 1; it <= max_iters; it++) {
        it_done = it;
        dispatch_apply((size_t)n_thr, dq, ^(size_t t) {
            int b0 = (int)((t * (size_t)n_blks) / (size_t)n_thr);
            int b1 = (int)(((t + 1) * (size_t)n_blks) / (size_t)n_thr);
            double *lt = lhs_pool[t];
            memset(lt, 0, sizeof(double) * (size_t)ot->n_orb);
            for (int b = b0; b < b1; b++) {
                WedBlock *wb = &blks[b];
                int n2 = wb->dim * wb->dim;
                for (int k = 0; k < n2; k++) {
                    double v = wb->Y[k] - wb->U[k];
                    wb->Xp[k] = v;
                    for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) lt[wb->orb_ids[pp]] += wb->weights[pp] * v;
                }
            }
        });
        for (int o = 0; o < ot->n_orb; o++) {
            double s = 0.0;
            for (int t = 0; t < n_thr; t++) s += lhs_pool[t][o];
            lhs[o] = s;
            diff[o] = (ot->cnt[o] > 1e-12) ? ((s - ot->c[o]) / ot->cnt[o]) : 0.0;
        }
        dispatch_apply((size_t)n_thr, dq, ^(size_t t) {
            int b0 = (int)((t * (size_t)n_blks) / (size_t)n_thr);
            int b1 = (int)(((t + 1) * (size_t)n_blks) / (size_t)n_thr);
            double psq = 0.0, dsq = 0.0;
            Scratch *sct = sc_pool[t];
            for (int b = b0; b < b1; b++) {
                WedBlock *wb = &blks[b];
                int n2 = wb->dim * wb->dim;
                for (int k = 0; k < n2; k++) {
                    double corr = 0.0;
                    for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) corr += wb->weights[pp] * diff[wb->orb_ids[pp]];
                    double xk = wb->Xp[k] - corr;
                    double yold = wb->Y[k];
                    wb->X[k] = xk;
                    wb->Xp[k] = yold;
                    wb->Z[k] = alpha * xk + (1.0 - alpha) * yold + wb->U[k];
                }
                proj_psd(wb, sct);
                for (int k = 0; k < n2; k++) {
                    double xk = wb->X[k], yk = wb->Y[k], yold = wb->Xp[k];
                    double d = xk - yk; psq += d * d;
                    double dy = yk - yold; dsq += dy * dy;
                    wb->U[k] += (alpha * xk + (1.0 - alpha) * yold - yk);
                }
            }
            prim_t[t] = psq;
            dual_t[t] = dsq;
        });
        double prim_sq = 0.0, dual_sq = 0.0;
        for (int t = 0; t < n_thr; t++) { prim_sq += prim_t[t]; dual_sq += dual_t[t]; }

        if (it % log_every == 0 || it == max_iters) {
            dispatch_apply((size_t)n_thr, dq, ^(size_t t) {
                int b0 = (int)((t * (size_t)n_blks) / (size_t)n_thr);
                int b1 = (int)(((t + 1) * (size_t)n_blks) / (size_t)n_thr);
                double *lt = lhs_pool[t];
                memset(lt, 0, sizeof(double) * (size_t)ot->n_orb);
                double me = 1e30, usq = 0.0;
                Scratch *sct = sc_pool[t];
                for (int b = b0; b < b1; b++) {
                    WedBlock *wb = &blks[b];
                    int n = wb->dim, n2 = n * n;
                    for (int k = 0; k < n2; k++) {
                        double v = wb->Y[k];
                        usq += wb->U[k] * wb->U[k];
                        for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) lt[wb->orb_ids[pp]] += wb->weights[pp] * v;
                    }
                    double *tZ = malloc(sizeof(double) * (size_t)n2), *tW = malloc(sizeof(double) * (size_t)n);
                    memcpy(tZ, wb->X, sizeof(double) * (size_t)n2);
                    run_eig("N", n, tZ, tW, sct, wb->tag);
                    if (tW[0] < me) me = tW[0];
                    free(tZ); free(tW);
                }
                min_eig_t[t] = me;
                unorm_t[t] = usq;
            });
            double res_sq = 0.0, max_abs = 0.0, min_eig_X = 1e30, unorm_sq = 0.0;
            for (int t = 0; t < n_thr; t++) {
                if (min_eig_t[t] < min_eig_X) min_eig_X = min_eig_t[t];
                unorm_sq += unorm_t[t];
            }
            total_qr = 0; for (int t = 0; t < n_thr; t++) total_qr += sc_pool[t]->qr_fallbacks;
            for (int o = 0; o < ot->n_orb; o++) {
                double s = 0.0; for (int t = 0; t < n_thr; t++) s += lhs_pool[t][o];
                lhs[o] = s;
                double e = s - ot->c[o]; res_sq += e * e;
                double ae = fabs(e) * ot->c_scale; if (ae > max_abs) max_abs = ae;
            }
            double rel_res = sqrt(res_sq);
            clock_gettime(CLOCK_MONOTONIC, &t_now);
            double elapsed = (double)(t_now.tv_sec - t_start.tv_sec) + 1e-9 * (double)(t_now.tv_nsec - t_start.tv_nsec);
            final_res = rel_res; final_mineig = min_eig_X; final_max_abs = max_abs;
            printf("  it=%5d | rel_res=%.3e | max_abs=%.3e | prim=%.3e | dual=%.3e | min_eigX=%+.3e | ||U||=%.3e | t=%.1fs\n",
                   it, rel_res, max_abs, sqrt(prim_sq), sqrt(dual_sq), min_eig_X, sqrt(unorm_sq), elapsed);
            fflush(stdout);
            if (rel_res < 1e-9 && min_eig_X > -1e-9) {
                converged = 1; break;
            }
        }
    }

    /* Compute ||A(X) - c||_inf and top-5 worst-residual orbits of Y */
    memset(lhs, 0, sizeof(double) * (size_t)ot->n_orb);
    for (int b = 0; b < n_blks; b++) {
        WedBlock *wb = &blks[b]; int n2 = wb->dim * wb->dim;
        for (int k = 0; k < n2; k++) {
            double v = wb->X[k];
            for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) lhs[wb->orb_ids[pp]] += wb->weights[pp] * v;
        }
    }
    double x_abs_max = 0.0;
    for (int o = 0; o < ot->n_orb; o++) {
        double ae = fabs(lhs[o] - ot->c[o]) * ot->c_scale;
        if (ae > x_abs_max) x_abs_max = ae;
    }
    memset(lhs, 0, sizeof(double) * (size_t)ot->n_orb);
    for (int b = 0; b < n_blks; b++) {
        WedBlock *wb = &blks[b]; int n2 = wb->dim * wb->dim;
        for (int k = 0; k < n2; k++) {
            double v = wb->Y[k];
            for (int pp = wb->ij_off[k]; pp < wb->ij_off[k + 1]; pp++) lhs[wb->orb_ids[pp]] += wb->weights[pp] * v;
        }
    }
    int top_orb[10] = {-1,-1,-1,-1,-1,-1,-1,-1,-1,-1};
    double top_abs[10] = {-1,-1,-1,-1,-1,-1,-1,-1,-1,-1};
    double top_err[10] = {0};
    for (int o = 0; o < ot->n_orb; o++) {
        double err = (lhs[o] - ot->c[o]) * ot->c_scale;
        double ae = fabs(err);
        for (int r = 0; r < 10; r++) {
            if (ae > top_abs[r]) {
                for (int s = 9; s > r; s--) { top_abs[s] = top_abs[s - 1]; top_orb[s] = top_orb[s - 1]; top_err[s] = top_err[s - 1]; }
                top_abs[r] = ae; top_orb[r] = o; top_err[r] = err; break;
            }
        }
    }
    printf("  ||A(X)-c||_inf=%.3e | Top-10 worst-residual orbits of Y:\n", x_abs_max);
    for (int r = 0; r < 10 && top_orb[r] >= 0; r++) {
        int o = top_orb[r];
        printf("    #%2d orb=%5d c_orig=%6.0f err_Y=%+.3e cnt=%.3e ", r + 1, o, ot->c_orig[o], top_err[r], ot->cnt[o]);
        print_orbit_matching(ot, o);
        printf("\n");
    }

    if (save_path) {
        FILE *fp = fopen(save_path, "wb");
        if (!fp) { fprintf(stderr, "FATAL cannot open save_ckpt: %s\n", save_path); return 1; }
        int32_t m_out = (int32_t)m, n_blks_out = (int32_t)n_blks; int64_t rv_out = (int64_t)red_vars;
        fwrite(&m_out, sizeof(int32_t), 1, fp);
        fwrite(&n_blks_out, sizeof(int32_t), 1, fp);
        fwrite(&rv_out, sizeof(int64_t), 1, fp);
        long long n_bytes = (long long)(sizeof(int32_t) * 2 + sizeof(int64_t));
        for (int b = 0; b < n_blks; b++) {
            int32_t dim_out = (int32_t)blks[b].dim;
            size_t d2 = (size_t)dim_out * (size_t)dim_out;
            fwrite(&dim_out, sizeof(int32_t), 1, fp);
            fwrite(blks[b].X, sizeof(double), d2, fp);
            fwrite(blks[b].Y, sizeof(double), d2, fp);
            fwrite(blks[b].U, sizeof(double), d2, fp);
            n_bytes += (long long)sizeof(int32_t) + 3LL * (long long)(d2 * sizeof(double));
        }
        fclose(fp);
        printf("Saved checkpoint: %s (%.2f MB)\n", save_path, (double)n_bytes / (1024.0 * 1024.0));
    }

    if (converged) {
        printf("STATUS: FEASIBLE (rel_res=%.3e, max_abs=%.3e, min_eig(X)=%+.3e, qr=%lld)\n",
               final_res, final_max_abs, final_mineig, total_qr);
    } else {
        double du_sq = 0.0;
        for (int b = 0; b < n_blks; b++) {
            size_t d2 = (size_t)blks[b].dim * (size_t)blks[b].dim;
            const double *u0 = U_init + u_off[b];
            for (size_t k = 0; k < d2; k++) { double d = blks[b].U[k] - u0[k]; du_sq += d * d; }
        }
        printf("  ||dU||_F=%.6e | ||dU||_F/iter=%.6e (iters=%d)\n",
               sqrt(du_sq), (it_done > 0) ? sqrt(du_sq) / (double)it_done : 0.0, it_done);
        run_dual_audit("Y-X", ot, blks, n_blks, 0, U_init, u_off, n_thr, sc_pool, lhs_pool, dq);
        run_dual_audit("-U",  ot, blks, n_blks, 1, U_init, u_off, n_thr, sc_pool, lhs_pool, dq);
        run_dual_audit("-dU", ot, blks, n_blks, 2, U_init, u_off, n_thr, sc_pool, lhs_pool, dq);
        printf("STATUS: NOT_CONVERGED_OR_INFEASIBLE (rel_res=%.3e, max_abs=%.3e, min_eig(X)=%+.3e, qr=%lld)\n",
               final_res, final_max_abs, final_mineig, total_qr);
    }
    return 0;
}
