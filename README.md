# Conjectures

AI-assisted counterexample searches on recent open conjectures. Each claim is labeled by how far it has been checked.
One folder per conjecture; each has a RESULT.md with details, the scripts, and raw results.

## Verification status

| Conjecture | Source | Claim | Computer-checked | Outside AI review | Lean statement | Reviewed by a person |
|---|---|---|---|---|---|---|
| OOOOOOB Version C, Conjecture 3.1 | arXiv 2605.23213 | False: piles 1,1,2,2,3,3,4,4,5,5,6,6,7,7,7 (63 tokens) is N, not P | Yes, two independent programs (`search.c`, `check.py`) | Confirmed by two models | No | No |
| Class 69 mesh patterns on involutions | arXiv 2605.19429, Appendix B row 69 | No counterexample: the four patterns are equidistributed on involutions for n <= 17 | Yes (C, cross-checked with Python for n <= 11) | Not yet | No | No |
| 2-sumfree preperiod, Conjecture 9 | arXiv 2609.18522 | Printed Definition 8 (h2) fails for every even f >= 8 (e.g. f=8, d=59: preperiod 265, printed 645/2); leading coefficient should be (9f+14+2s)/4 (a fitted repair, not proved) | Yes, two independent programs (`sumfree.c` with Theorem 15 certificate, `check_even_f.py`) | Confirmed by two models | No | No |

Nothing here has been sent to the authors or published.

## Running
C programs: `cc -O2 -o <name> <file>.c`. Python: `python3 -I <script>.py`. See each RESULT.md for arguments.
