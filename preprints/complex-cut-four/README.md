# The complex cut body on four labels

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Lean proof guide](proofs/lean/README.md) · [Kernel replay](proofs/lean/REPLAY.log)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematics, formalization, checking and writing. The manuscript is primarily AI-generated and has not undergone human review.

## Which correlations come from four phases?

A Hermitian matrix $C$ with unit diagonal is a phase mixture if it is a convex combination of matrices $xx^*$ with $|x_i|=1$. For four labels, membership is equivalent to having a positive semidefinite completion on the six monomials

$$
(1,x,y,z,y/x,z/x).
$$

The completion has unit diagonal, leading block $C$ and equal entries whenever the corresponding monomial quotients coincide. This is the projected lifting in [Sinjorgo, Sotirov and Anjos, Conjecture 1](https://arxiv.org/abs/2402.04731) and [Sinjorgo, Conjecture 3.36](https://doi.org/10.26116/tisem.63859127). An individual completion need not be a phase mixture.

Theorem 2 gives a direct scalar test using four principal minors and four oriented triangle products. Theorem 3 shows that every member is a convex combination of at most four rank-one phase matrices. A rank-three input may require all four terms, as already illustrated by [Girard et al., Example 16](https://arxiv.org/abs/2003.14405). The paper gives a rational example with a unique lift of rank four. It credits the changes to the earlier rank arguments in §1.5 of Sinjorgo’s dissertation.

## Verification

Lean 4.33.1 covers the projection, the sum of squares formula for real linear objectives, scalar membership, decomposition length, rank-three sign criterion and two rank examples. The classification of proper exposed faces meeting the positive definite cone and the associated uniqueness assertion have written proofs only.

Run the following from this directory with Python 3.10 or later.

~~~sh
python3 -B proofs/check_evidence.py
~~~

This compares the packaged inputs with three archived verification runs. It checks the 158 input digests, dependency revisions, module and declaration counts, selected theorem reports and replay records. A fresh kernel check requires the steps in the [proof guide](proofs/lean/README.md).

To typeset the manuscript, run these commands from this directory in a copy with pdfLaTeX installed.

~~~sh
cd paper
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error main.tex
done
~~~
