# OOOOOOB Version C, Conjecture 3.1 (Danai, Ellis, Thanatipanonda, arXiv 2605.23213)

Conjecture: with a_i >= 2 piles of each size 1..n, and the position not exactly 1,1,2,2,3,3,3,
the position is a P-position iff the total number of tokens is a multiple of 3.
(Move: take one token from any pile, or one token from each of two piles.)

## Result (Nov 25, 2026): counterexample, status COMPUTER-CHECKED (two independent programs). Not Lean-formalized, not reviewed by a person.

Smallest counterexample found (n = 7): piles 1,1,2,2,3,3,4,4,5,5,6,6,7,7,7
- 63 tokens (multiple of 3), so the conjecture predicts P.
- It is an N-position: taking one token from each of the two 1-piles leaves
  2,2,3,3,4,4,5,5,6,6,7,7,7, which is a P-position.

The other direction also fails: 1,1,2,2,3,3,4,4,5,5,6,6,7,7,7,7 (70 tokens) is a P-position.
For n = 8, the all-twos position (two piles of each size 1..8, 72 tokens) is an N-position.

Ranges (c_i = piles of size i, 2 <= c_i <= A):
| n | A | positions tested | mismatches |
|---|---|---|---|
| 3 | 12 | 1,331 | 0 (the stated exception excluded) |
| 4 | 10 | 6,561 | 0 |
| 5 | 8 | 16,807 | 0 |
| 6 | 12 | 1,771,561 | 0 |
| 7 | 9 | 2,097,152 | 224 |
| 8 | 7 | 1,679,616 | 7,414 |

Every n = 7 and n = 8 failure has some size with exactly 2 piles. With at least 3 piles of
each size the rule held for n = 7 (A = 9) and n = 8 (A = 7): an amended conjecture.

Side note: as printed, the conjecture also fails at n = 2 (1,1,2,2 and 1,1,2,2,2,2,2 are N with
6 and 12 tokens). The paper's own Lemma 3.3 lists these as exceptions, so the authors likely meant n >= 3.

Files: search.c (counts-vector memo search; compile outside this folder, it is mounted noexec),
check.py (independent sorted-tuple search, with sanity checks against Lemmas 3.1 and 3.3),
results-raw.txt (raw output).

## Outside review (Nov 26, 2026)
Two other AI models, each writing its own solver from the paper, confirmed every outcome above, including
the 61-token P-position after the winning move, with checkable winning-strategy certificates. One also found
that the rule fails along the whole line of two piles of each size 1..6 plus a7 sevens for a7 = 3, 4, 6, 7, 9, 10, 12,
and that 3,2,2,2,2,2,5 (counts; 78 tokens) is an N-position, matching our search. No person has reviewed this yet.
The 'at least 3 piles of each size' observation is a finite-range observation only (n <= 8), not a theorem.

---

## Lean 4.33.1 Formalization & Preprint (`preprints/10-danai-ellis-thanatipanonda-oooooob/`)

A complete, zero-Mathlib Lean 4.33.1 kernel-verified disproof of both directions at $n = 7$ (`G1` 63 tokens $\mathcal{N}$, `G2` 70 tokens $\mathcal{P}$), together with two independent exact C verifiers refuting the amended $a_i \ge 3$ threshold at $n = 9$ (both `(3,...,3)` 135 tokens $\mathcal{N}$ and `(4,3,...,3,4)` 145 tokens $\mathcal{P}$) and standalone `amsart` preprint, has been added in [`preprints/10-danai-ellis-thanatipanonda-oooooob/`](../preprints/10-danai-ellis-thanatipanonda-oooooob/).
