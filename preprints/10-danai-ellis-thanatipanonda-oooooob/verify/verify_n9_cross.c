/* Independent exact verifier 2 (packed 6-bit counts + FNV-1a open-addressed hash table)
 * Specifically cross-checks n=7 (G1, H1, G2), n=8 (all-2), and n=9 (all-3 & nearby a_i>=3)
 * with ZERO shared code or ranking algorithm against verify_oooooob.c.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

/* Pack c[1..9] (each <= 63) into 54 bits of uint64_t (6 bits per slot). */
#define HT_SIZE (1u << 26) /* 64M slots * 8 bytes = 512 MB */

static uint64_t *ht_key;
static uint8_t  *ht_val; /* 0 = empty, 1 = P, 2 = N */
static int G_n = 9;

static inline uint64_t pack_c(const int *c) {
  uint64_t k = 0;
  for (int i = 1; i <= G_n; i++) {
    k |= ((uint64_t)c[i] << (6 * (i - 1)));
  }
  return k;
}

static inline uint64_t mix64(uint64_t x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  x ^= x >> 31;
  return x;
}

static int win(int *c);

static int is_N(int *c) {
  uint64_t k = pack_c(c);
  if (k == 0) return 0; /* empty position is P */
  uint32_t idx = (uint32_t)(mix64(k) & (HT_SIZE - 1));
  while (1) {
    uint8_t v = ht_val[idx];
    if (v == 0) break;
    if (ht_key[idx] == k) return (v == 2);
    idx = (idx + 1) & (HT_SIZE - 1);
  }
  int w = win(c);
  /* Re-probe to insert (recursive calls might have touched table, but k isn't inserted yet) */
  idx = (uint32_t)(mix64(k) & (HT_SIZE - 1));
  while (ht_val[idx] != 0) idx = (idx + 1) & (HT_SIZE - 1);
  ht_key[idx] = k;
  ht_val[idx] = (uint8_t)(w ? 2 : 1);
  return w;
}

static int win(int *c) {
  for (int i = 1; i <= G_n; i++) {
    if (c[i] > 0) {
      c[i]--; if (i > 1) c[i - 1]++;
      int npos = is_N(c);
      c[i]++; if (i > 1) c[i - 1]--;
      if (!npos) return 1;
    }
  }
  for (int i = 1; i <= G_n; i++) {
    for (int j = i; j <= G_n; j++) {
      if (i == j ? c[i] < 2 : (c[i] == 0 || c[j] == 0)) continue;
      c[i]--; if (i > 1) c[i - 1]++;
      c[j]--; if (j > 1) c[j - 1]++;
      int npos = is_N(c);
      c[j]++; if (j > 1) c[j - 1]--;
      c[i]++; if (i > 1) c[i - 1]--;
      if (!npos) return 1;
    }
  }
  return 0;
}

int main(void) {
  ht_key = malloc((size_t)HT_SIZE * sizeof(uint64_t));
  ht_val = calloc(HT_SIZE, 1);
  if (!ht_key || !ht_val) {
    fprintf(stderr, "OOM\n");
    return 1;
  }

  /* Also cross-check n=7 full line (2,2,2,2,2,2,b) for b=2..28 */
  G_n = 7;
  memset(ht_val, 0, HT_SIZE);
  int line7_cnt = 0;
  int expected7[9] = {3, 4, 6, 7, 9, 10, 12, 13, 15};
  for (int b = 2; b <= 28; b++) {
    int v[10] = {0, 2,2,2,2,2,2,b,0,0};
    int tot = 42 + 7 * b;
    int isP = !is_N(v);
    if (isP != (tot % 3 == 0)) {
      assert(line7_cnt < 9 && b == expected7[line7_cnt]);
      line7_cnt++;
    }
  }
  assert(line7_cnt == 9);
  printf("[CROSS n=7] line (2,2,2,2,2,2,b) b=2..28 exact 9 mismatches verified.\n");

  /* Also cross-check n=8 all-2 and (2,...,2,4) with G_n = 8 */
  G_n = 8;
  memset(ht_val, 0, HT_SIZE);
  int e8_2[10]  = {0, 2,2,2,2,2,2,2,2,0};
  int e8_2p[10] = {0, 2,2,2,2,2,2,2,4,0};
  assert(is_N(e8_2) == 1);
  assert(is_N(e8_2p) == 0);
  printf("[CROSS n=8] all-2=N, (2,...,2,4)=P verified.\n");

  /* Verify n=9 all-3 -> N, (1,3,3,3,3,3,3,3,3) -> P, (3,...,3,4) -> N, (4,3,...,3,4) -> P */
  G_n = 9;
  memset(ht_val, 0, HT_SIZE);
  int a3[10] = {0, 3,3,3,3,3,3,3,3,3};
  int h3[10] = {0, 1,3,3,3,3,3,3,3,3};
  int a34[10] = {0, 3,3,3,3,3,3,3,3,4};
  int a434[10] = {0, 4,3,3,3,3,3,3,3,4};
  assert(is_N(a3) == 1);
  assert(is_N(h3) == 0);
  assert(is_N(a34) == 1);
  assert(is_N(a434) == 0);
  printf("[CROSS n=9] all-3=N, (1,3,...,3)=P, (3,...,3,4)=N, (4,3,...,3,4)=P verified.\n");
  free(ht_key);
  free(ht_val);
  return 0;
}
