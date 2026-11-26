# 2-sumfree preperiod formula (Conjecture 9, arXiv 2609.18522)

Paper: van Berkel and Bosma, "Periodicity conjectures for all 2-sumfree sequences" (Sep 2026).
Conjecture 9 says the preperiod length Q(d,f) of S_{f,f+d} equals K_r(h,f) from Definition 8,
where d = r + 2fh, 1 <= r <= 2f.

## Data
- `sumfree.c` computes the preperiod k and period p of D_{f,f+d} and certifies each answer with
  the paper's Theorem 15 (blocks [M,2M) .. [4M,5M) of the characteristic sequence identical, non-null).
- It reproduces the paper's Example 11 list for f = 9, d = 1..234 exactly, and Examples 2, 7, 18.
- `results/preperiods_f1-40_d1-500.txt`: all 20,000 pairs with f <= 40, d <= 500 (columns f d k p M).

## Result 1: the printed (h2) formula is wrong for every even f >= 8
For even f, the s < 0 classes (f+3 <= r < f + f/2) have leading coefficient (9f+14+2s)/4,
not the printed (9f+16+2s)/4. The printed formula even gives half-integers at odd h.
Example: f = 8, d = 59 (r = 11, h = 3): printed K = 645/2, computed k = 265.
Example: f = 12, d = 87 (r = 15, h = 3): printed K = 869/2, computed k = 361.
Example in an interior class, where the 16 -> 14 fix alone gives the exact value: f = 12, d = 89
(r = 17, h = 3, s = -1): printed K = 909/2, fixed formula 450, computed k = 450.
For every even f >= 8 the printed (h2) is a half-integer at every odd h, so it cannot be a preperiod.
- With 16 replaced by 14, the printed linear and constant terms of (h2) fit exactly from h = 3
  for every class r >= f+5, for every even f from 10 to 40 and d <= 500.
- Classes r = f+3 (f >= 8) and r = f+4 (f >= 10) need different lower terms: k = (2f+5)h^2 + (2f+10)h - 2 for r = f+3,
  and k = ((4f+11)h^2 + (4f+23)h)/2 + 1 for r = f+4 (h >= 3).
- These d are mostly <= 250, inside the range the paper's Theorem 16 says was checked, so this is most
  likely a misprint in Definition 8 rather than a wrong underlying pattern.

## Result 2: the growth pattern otherwise holds through d = 500
`growth_check.py` tests only growth rates (linear slope, or quadratic leading coefficient) per residue class.
No class whose pattern held for d <= 250 breaks for 250 < d <= 500 (0 of 1631 classes).
The other flagged classes are large f (>= 22) with too few points below 500 to see a stable pattern.

## Result 3: other lower-order terms in Definition 8
- Class (d), r = f: the data fit (4f+1)h + (4f+8) for h >= 4 and every f from 5 to 40, not the printed
  constant 5f-3. (An earlier version of this file said 5f-1, which is right only at f = 9.)
- The four edge classes r = f+3, f+4, 2f-3, 2f-2 (even and odd f) have the right leading coefficient
  but wrong lower terms: printed minus actual is (f+5)h + (f+6), (f+5)h + (f+4), (f+5)h + r and
  (f+5)h + r respectively, for h >= 3 (after the 16 -> 14 fix in (h2)).
- Class (j), r = f+2: the leading coefficient 4f+9 is right if h counts steps of 4f (h' = h/2);
  the lower terms are not. At f = 9 the data are 45h'^2 - 12.
- These classes include the paper's own f = 9 list, which the printed definition does not reproduce (`kformula.py`). The paper's "17341" for S_{3,248} is 17340
by both the definition's own formula and our computation.

## Outside review (Nov 26, 2026)
Two other AI models were each given the papers and a referee prompt and wrote their own code before
looking at ours. Both confirmed every number above, the transcription of (h2), and the paper's own
calibration examples (f = 9 list, S_{12,30}). Both stressed that the 14 coefficient is a fitted repair,
not a proof. No person has reviewed this yet.

## Verification status
| Claim | Status |
|---|---|
| Printed (h2) fails for every even f >= 8 (half-integer at odd h; e.g. f=12, d=89: 450 vs 909/2) | Computer-checked by two programs here, and independently by two outside AI models. Not in Lean. Not reviewed by a person. |
| Corrected (h2) coefficient (9f+14+2s)/4 fits even f 8..40, d <= 500 | Computer-checked (C). Pattern fit, not a proof. |
| No growth-rate break between d = 250 and d = 500 for f <= 40 | Computer-checked (C). Not reviewed. |
| Lower terms of (d), (j) and the four edge classes are wrong as printed | Computer-checked (C); also found by one outside AI model. Not reviewed by a person. |
