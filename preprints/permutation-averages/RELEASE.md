# Permutation averages of balanced real stable forms

Jon McBee · Version 1.0 · December 12, 2026

[Manuscript](manuscript.pdf) · [Sources and reproduction](README.md) · [Licenses](LICENSES.md)

This is an unrefereed, primarily AI-generated preprint. The final page describes the role of AI and the scope of earlier results. No human verification is claimed.

## Verification scope

The [exact calculations](proofs/witnesses.py) reproduced on Python 3.12.16 and 3.14.6. The two noncommuting minima, at distances 9/10 and 6/5, give squarefree coefficients 81/200 and 18/25. The checks also cover 4,030 choices of variable count, orbit size and test family. The PDF rebuilt identically on the release machine.

The [Lean file](proofs/Pencil.lean) contains ten supporting lemmas. They compiled under Lean 4.33.1 using the pinned Mathlib dependencies. The axiom reports contain only propext, Classical.choice and Quot.sound. The three main theorems are proved in the text. The finite calculations and partial formalization do not establish those theorems on their own.

## File integrity

The [SHA-256 manifest](SHA256SUMS) covers the PDF, sources, verification files, licenses and this note. The manuscript SHA-256 is `1a13abeeebeededec6a98e56666ada8729b40a5f5036aaa5f4ca34422fc4cdab`.
