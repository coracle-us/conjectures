Subject: Counterexamples to Conjecture 3.1 of "Generalizing OOOOOOB" (Discrete Math. Lett. 18 (2026), arXiv:2605.23213) — including n = 7, n = 8, and n = 9 (a_i >= 3)

Dear Professors Ellis, Danai, and Thanatipanonda,

I enjoyed reading your paper "Generalizing OOOOOOB" (Discrete Mathematics Letters 18 (2026), 129-136; arXiv:2605.23213v1). While checking Conjecture 3.1 (on Version C positions with a_i >= 2 piles of each size 1..n), we found that the conjecture fails in both directions beginning at n = 7, and that the natural amended threshold a_i >= 3 also fails in both directions at n = 9.

Summary of the minimal counterexamples (writing counts (a_1, ..., a_n)):

1. n = 7 (both directions of Conjecture 3.1 fail):
   - Forward failure: G_1 = (2,2,2,2,2,2,3) has 63 tokens (0 mod 3), yet is an N-position: removing one token from each of the two 1-piles moves to H_1 = (0,2,2,2,2,2,3) (61 tokens, 1 mod 3), which is a P-position. (G_1 has 10 P-options in total, all with 61 tokens.)
   - Reverse failure: G_2 = (2,2,2,2,2,2,4) has 70 tokens (1 mod 3), yet is a P-position.
   - Along the line (2,2,2,2,2,2,b) for b = 2..28, the phase shift forms a finite nine-point island of mismatches at b in {3, 4, 6, 7, 9, 10, 12, 13, 15} before returning to the mod-3 rule for 16 <= b <= 28.

2. n = 8 (symmetric all-twos failure):
   - (2,2,2,2,2,2,2,2) has 72 tokens (0 mod 3), yet is an N-position with 27 P-options of 70 tokens. Likewise (2,2,2,2,2,2,2,4) has 88 tokens (1 mod 3) and is a P-position.

3. n = 9 (refuting the amended threshold a_i >= 3):
   - All-threes (3,3,3,3,3,3,3,3,3) has 135 tokens (0 mod 3), yet is an N-position with 15 P-options of 133 tokens (starting with (1,3,3,3,3,3,3,3,3)).
   - Reversely, (4,3,3,3,3,3,3,3,4) has 145 tokens (1 mod 3), yet is a P-position.

To rule out implementation or arithmetic errors, the n = 7 disproof (both directions, starting from the formal list-based Version C rules and Lemma 1.1) is formalized end-to-end in zero-Mathlib Lean 4.33.1 via a shared 11,680-node winning-strategy certificate, and all n <= 9 findings are cross-checked between two independent C solvers (combinadic DP vs. 64-bit packed hash table) and an exact Python verifier.

Preprint, Lean 4 source, and exact verifiers are available at:
  Zenodo DOI: https://doi.org/10.5281/zenodo.25021322 (Concept DOI: https://doi.org/10.5281/zenodo.25021321)
  GitHub: https://github.com/coracle-us/conjectures/tree/main/preprints/10-danai-ellis-thanatipanonda-oooooob

With best regards,
Jon McBee
Independent Researcher (Coracle)
jon@coracle.us | ORCID: 0009-0000-7524-4470
