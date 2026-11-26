# Class 69 mesh patterns on involutions

Source: arXiv 2605.19429, Appendix B, row 69 (Wilf class of length-2 mesh patterns).
Question tested: are the patterns in Class 69 also equidistributed on involutions?

## What the class is
`identify_class69.py` enumerates all 1024 length-2 mesh patterns and keeps those whose
distribution on S_n matches row 69 for n = 4..7. It finds 8 patterns (4 shading sets, each with
tau = 12 and tau = 21). Sanity check in the same script: descents reproduce the Eulerian numbers.

## Result
- `involution_groups.py` (pure Python) splits the 8 patterns by their distribution on involutions.
  Indices {2,3,6,7} stay equidistributed through n = 11; the others separate earlier.
- `invol_dist.c` counts the four survivors (A, B = rc(A), C, D = rc(C)) on involutions,
  split by the partner of 1. C and Python agree for n <= 11.
- A, B, C and D have identical occurrence distributions on involutions for every n up to 17.
  Totals: n=16 46,206,736 involutions; n=17 211,799,312 involutions (matches OEIS A000085).
- Raw counts per n are in `results/` (n=17 in three parts; merged totals above).

## Verification status
| Claim | Status |
|---|---|
| The four surviving patterns are equidistributed on involutions for n <= 17 | Computer-checked (C, cross-checked against Python for n <= 11). Not in Lean. Not reviewed. |
| The other four Class 69 patterns are not | Computer-checked (Python). Not in Lean. Not reviewed. |

No counterexample found for the four survivors. This is evidence, not a proof.
