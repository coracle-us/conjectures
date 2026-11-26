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

## Result 3: lower-order terms in the printed f = 9 data
The printed constants in several classes (for example (d), which needs 5f-1 rather than 5f-3, and (j))
do not reproduce the paper's own f = 9 list (`kformula.py`). The paper's "17341" for S_{3,248} is 17340
by both the definition's own formula and our computation.

## Verification status
| Claim | Status |
|---|---|
| Printed (h2) leading coefficient fails for even f (e.g. f=8, d=59: 265 vs 645/2) | Computer-checked by two programs (C with Theorem 15 certificate, independent Python `check_even_f.py`). Not in Lean. Not reviewed. |
| Corrected (h2) coefficient (9f+14+2s)/4 fits even f 8..40, d <= 500 | Computer-checked (C). Pattern fit, not a proof. |
| No growth-rate break between d = 250 and d = 500 for f <= 40 | Computer-checked (C). Not reviewed. |
| Printed constants in (d), (j) disagree with the paper's f = 9 list | Computer-checked (C plus `kformula.py`). Not reviewed. |
