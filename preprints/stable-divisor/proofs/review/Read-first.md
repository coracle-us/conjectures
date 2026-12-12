# Independent review protocol

Give one reviewer **only** [Original.md](Original.md). Ask for a counterexample or an independent derivation. Give a second reviewer **only** [StableContent.lean](StableContent.lean) and ask for a translation into ordinary mathematics, including ranges, zero cases, natural subtraction and prime-power directions. Compare the outputs before showing either reviewer the draft or proof files.

The source for the motivation is Ercan's [Theorem 13 and the discussion on p. 19](https://arxiv.org/pdf/2612.11136v1#page=14). These claims refine a known existence theorem. They do not resolve the general Alon–Tarsi conjecture.

After the blind pass, examine the [draft](../../manuscript.pdf), the [link to the formal statements](../lean/Rect/StableReview.lean), and the [verification report](../evidence/axioms.log). The statement sheet is byte-identical to the one used in the build. The structural link to graph signs and Specht Gram entries and the finite checks on pp. 9–10 require separate review.

