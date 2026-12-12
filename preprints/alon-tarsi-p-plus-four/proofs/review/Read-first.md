# Blind review instructions

Send only **Original.md** to a mathematical reviewer first. Ask for an independent formalization of the five-instance question, with all parity and counting conventions explicit.

Send **Blind.lean** to a translation reviewer without the proof. Ask them to translate each definition into mathematics, to try to find degeneracies at small orders and to distinguish the universal question, the five cases and the extra congruences. Compare the two readings before showing any proof.

For a skeptical formal review, work from a fresh copy of **../lean/**. Confirm that **Blind.lean** is byte-identical to this one, examine **PlusFour/Review.lean**, build from source and print the axioms. Verify that every named result is unconditional at its stated scope. Search for accidental assumptions, reinterpretations of the sign, unproved arithmetic, hidden changes of definitions and any reliance on unchecked code.

For a separate prior-art check, look for an earlier proof of any one of the five instances, including papers on different normalizations of the signed count. A duplicate result or an attribution issue matters even when the Lean proof checks.

Please return a specific falsifying instance, source or line number for any objection, along with a confidence assessment. These are review instructions. No independent review is implied.
