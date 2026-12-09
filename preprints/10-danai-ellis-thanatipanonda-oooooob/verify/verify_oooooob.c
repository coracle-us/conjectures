/* Independent exact verifier 1 (combinadic memoization) for OOOOOOB Version C
 * (Danai, Ellis, Thanatipanonda, Discrete Math. Lett. 18 (2026), arXiv:2605.23213).
 *
 * State representation: c[1..n] counts of piles of size 1..n (empty piles dropped).
 * Rank: combinadic bijection onto 0 .. C(P+n, n) - 1 for sum(c) <= P.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

typedef unsigned long long u64;
static int n, P;
static u64 B[256][16];
static unsigned char *memo = NULL;

static void init_binom(void) {
  for (int a = 0; a < 256; a++) {
    B[a][0] = 1;
    for (int b = 1; b < 16; b++) {
      B[a][b] = a ? (B[a - 1][b - 1] + B[a - 1][b]) : 0;
    }
  }
}

static u64 rnk(const int *c) {
  u64 r = 0;
  int s = 0;
  for (int i = 1; i <= n; i++) {
    s += c[i];
    r += B[s + i - 1][i];
  }
  return r;
}

static int win(int *c);

static int outcome(int *c) {
  u64 r = rnk(c);
  if (memo[r]) return memo[r] - 1;
  int w = win(c);
  memo[r] = (unsigned char)(w + 1);
  return w;
}

static int win(int *c) {
  for (int i = 1; i <= n; i++) {
    if (c[i]) {
      c[i]--;
      if (i > 1) c[i - 1]++;
      int o = outcome(c);
      c[i]++;
      if (i > 1) c[i - 1]--;
      if (!o) return 1;
    }
  }
  for (int i = 1; i <= n; i++) {
    for (int j = i; j <= n; j++) {
      if (i == j ? c[i] < 2 : (!c[i] || !c[j])) continue;
      c[i]--; if (i > 1) c[i - 1]++;
      c[j]--; if (j > 1) c[j - 1]++;
      int o = outcome(c);
      c[j]++; if (j > 1) c[j - 1]--;
      c[i]++; if (i > 1) c[i - 1]--;
      if (!o) return 1;
    }
  }
  return 0;
}

static void alloc_table(int nn, int PP) {
  free(memo);
  n = nn;
  P = PP;
  u64 N = B[P + n][n];
  memo = calloc(N, 1);
  if (!memo) {
    fprintf(stderr, "OOM for n=%d P=%d (%llu states)\n", n, P, N);
    exit(1);
  }
}

static int count_p_options(int *c, int first_opt[16]) {
  int cnt = 0;
  for (int i = 1; i <= n; i++) {
    if (c[i]) {
      c[i]--; if (i > 1) c[i - 1]++;
      if (!outcome(c)) {
        if (cnt == 0 && first_opt) memcpy(first_opt, c, 16 * sizeof(int));
        cnt++;
      }
      c[i]++; if (i > 1) c[i - 1]--;
    }
  }
  for (int i = 1; i <= n; i++) {
    for (int j = i; j <= n; j++) {
      if (i == j ? c[i] < 2 : (!c[i] || !c[j])) continue;
      c[i]--; if (i > 1) c[i - 1]++;
      c[j]--; if (j > 1) c[j - 1]++;
      if (!outcome(c)) {
        if (cnt == 0 && first_opt) memcpy(first_opt, c, 16 * sizeof(int));
        cnt++;
      }
      c[j]++; if (j > 1) c[j - 1]--;
      c[i]++; if (i > 1) c[i - 1]--;
    }
  }
  return cnt;
}

static int total_tokens(const int *c) {
  int t = 0;
  for (int i = 1; i <= n; i++) t += i * c[i];
  return t;
}

int main(void) {
  init_binom();

  /* 1. Calibration checks (n=3, P=10) */
  alloc_table(3, 10);
  {
    int c1[16] = {0, 0, 3, 0}; /* (2,2,2) -> P */
    int c2[16] = {0, 2, 2, 3}; /* stated exception -> N */
    int c3[16] = {0, 0, 2, 3}; /* Lemma 3.3 sporadic -> P */
    int c4[16] = {0, 1, 0, 2}; /* Lemma 3.3 sporadic -> P */
    int c5[16] = {0, 1, 1, 2}; /* Lemma 3.3 exception -> N */
    assert(!outcome(c1));
    assert(outcome(c2));
    assert(!outcome(c3));
    assert(!outcome(c4));
    assert(outcome(c5));
  }
  printf("[CAL] Paper calibration lemmas passed.\n");

  /* 2. n=2 literal boundary cases */
  alloc_table(2, 8);
  {
    int a[16] = {0, 2, 2};
    int b[16] = {0, 2, 5};
    assert(outcome(a) && total_tokens(a) == 6);
    assert(outcome(b) && total_tokens(b) == 12);
    printf("[n=2] (2,2) tot=6 actual=N; (2,5) tot=12 actual=N\n");
  }

  /* 3. n=7 witnesses, finite island along (2,2,2,2,2,2,b) for b=2..28, and all c_i>=3 up to sum 32 */
  alloc_table(7, 40);
  {
    int g1[16] = {0, 2, 2, 2, 2, 2, 2, 3};
    int h1[16] = {0, 0, 2, 2, 2, 2, 2, 3};
    int g2[16] = {0, 2, 2, 2, 2, 2, 2, 4};
    int first_opt[16] = {0};
    int np = count_p_options(g1, first_opt);
    assert(outcome(g1) && total_tokens(g1) == 63);
    assert(!outcome(h1) && total_tokens(h1) == 61);
    assert(np == 10);
    assert(!outcome(g2) && total_tokens(g2) == 70);
    printf("[n=7] G1=(2,2,2,2,2,2,3) tot=63 actual=N P_opts=%d; H1=(0,2,2,2,2,2,3) tot=61 actual=P; G2=(2,2,2,2,2,2,4) tot=70 actual=P\n", np);

    printf("[n=7] Line (2,2,2,2,2,2,b) b=2..28 mismatches:");
    int line_mis = 0;
    for (int b = 2; b <= 28; b++) {
      int v[16] = {0, 2, 2, 2, 2, 2, 2, b};
      int t = total_tokens(v);
      int p = !outcome(v);
      if (p != (t % 3 == 0)) {
        line_mis++;
        printf(" (b=%d,tot=%d,%c)", b, t, p ? 'P' : 'N');
      }
    }
    printf(" | total=%d\n", line_mis);

    int bad3 = 0;
    int maxs = 32;
    for (int c1 = 3; c1 <= 14; c1++)
    for (int c2 = 3; c1 + c2 <= maxs - 15; c2++)
    for (int c3 = 3; c1 + c2 + c3 <= maxs - 12; c3++)
    for (int c4 = 3; c1 + c2 + c3 + c4 <= maxs - 9; c4++)
    for (int c5 = 3; c1 + c2 + c3 + c4 + c5 <= maxs - 6; c5++)
    for (int c6 = 3; c1 + c2 + c3 + c4 + c5 + c6 <= maxs - 3; c6++)
    for (int c7 = 3; c1 + c2 + c3 + c4 + c5 + c6 + c7 <= maxs; c7++) {
      int v[16] = {0, c1, c2, c3, c4, c5, c6, c7};
      int t = total_tokens(v);
      if ((!outcome(v)) != (t % 3 == 0)) bad3++;
    }
    assert(bad3 == 0);
    printf("[n=7] All c_i>=3 with sum(c_i)<=32 mismatches: %d\n", bad3);
  }

  /* 4. n=8 witnesses */
  alloc_table(8, 24);
  {
    int e2[16] = {0, 2, 2, 2, 2, 2, 2, 2, 2};
    int e2p[16] = {0, 2, 2, 2, 2, 2, 2, 2, 4};
    int e3[16] = {0, 3, 3, 3, 3, 3, 3, 3, 3};
    int np = count_p_options(e2, NULL);
    assert(outcome(e2) && total_tokens(e2) == 72 && np == 27);
    assert(!outcome(e2p) && total_tokens(e2p) == 88);
    assert(!outcome(e3) && total_tokens(e3) == 108);
    printf("[n=8] all-2 tot=72 actual=N P_opts=%d; (2,..,2,4) tot=88 actual=P; all-3 tot=108 actual=P\n", np);
  }

  /* 5. n=9 witnesses including refutation of amended a_i >= 3 */
  alloc_table(9, 30);
  {
    int a2[16] = {0, 2, 2, 2, 2, 2, 2, 2, 2, 2};
    int a23[16] = {0, 2, 2, 2, 2, 2, 2, 2, 2, 3};
    int a24[16] = {0, 2, 2, 2, 2, 2, 2, 2, 2, 4};
    assert(outcome(a2) && total_tokens(a2) == 90);
    assert(outcome(a23) && total_tokens(a23) == 99);
    assert(outcome(a24) && total_tokens(a24) == 108);

    int a3[16] = {0, 3, 3, 3, 3, 3, 3, 3, 3, 3};
    int opt[16] = {0};
    int np3 = count_p_options(a3, opt);
    assert(outcome(a3) && total_tokens(a3) == 135 && np3 == 15);
    assert(!outcome(opt) && total_tokens(opt) == 133);
    printf("[n=9] all-3 tot=135 actual=N P_opts=%d first_opt=(%d,%d,%d,%d,%d,%d,%d,%d,%d)\n",
           np3, opt[1], opt[2], opt[3], opt[4], opt[5], opt[6], opt[7], opt[8], opt[9]);

    /* Exhaustively check all n=9 vectors with c_i >= 3 and sum(c_i) <= 30 (total <= 27 + 3 extras = 220 vectors) */
    int c9[16];
    int mis3_n9 = 0;
    for (int i = 1; i <= 9; i++) c9[i] = 3;
    /* Iterate non-negative extras e1..e9 with sum(e) <= 3 */
    for (int e1 = 0; e1 <= 3; e1++)
    for (int e2 = 0; e1 + e2 <= 3; e2++)
    for (int e3 = 0; e1 + e2 + e3 <= 3; e3++)
    for (int e4 = 0; e1 + e2 + e3 + e4 <= 3; e4++)
    for (int e5 = 0; e1 + e2 + e3 + e4 + e5 <= 3; e5++)
    for (int e6 = 0; e1 + e2 + e3 + e4 + e5 + e6 <= 3; e6++)
    for (int e7 = 0; e1 + e2 + e3 + e4 + e5 + e6 + e7 <= 3; e7++)
    for (int e8 = 0; e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 <= 3; e8++)
    for (int e9 = 0; e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 <= 3; e9++) {
      int v[16] = {0, 3+e1, 3+e2, 3+e3, 3+e4, 3+e5, 3+e6, 3+e7, 3+e8, 3+e9};
      int t = total_tokens(v);
      int p = !outcome(v);
      if (p != (t % 3 == 0)) {
        mis3_n9++;
        if (mis3_n9 <= 25) {
          printf("  [n=9 c>=3 MISMATCH] (%d,%d,%d,%d,%d,%d,%d,%d,%d) tot=%d mod3=%d actual=%c\n",
                 v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9], t, t%3, p?'P':'N');
        }
      }
    }
    printf("[n=9] All c_i>=3 with sum(c_i)<=30 mismatches: %d\n", mis3_n9);
  }

  free(memo);
  printf("ALL_C_CHECKS_PASSED\n");
  return 0;
}
