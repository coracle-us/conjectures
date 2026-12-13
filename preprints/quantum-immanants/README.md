# Two trace obstructions for quantum immanants

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX](paper/main.tex) · [Lean results](proofs/lean/Immanant/Result.lean) · [Two conventions](proofs/lean/Immanant/Applied.lean)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematics, formal proofs, computations and writing. This preprint is primarily AI-generated and has not undergone human review.

## Which expansion fails?

[Konvalinka and Skandera, Problem 5.8](https://doi.org/10.4153/CJM-2010-082-7) asks about character immanants on generalized submatrices. We evaluate their formula (4.5) by repeating rows and columns in order, with scalar coefficients and no permutation-dependent factor on coincident labels. Both the printed matrix and the original matrix in (5.10) give counterexamples even when all Hecke traces are allowed.

* For generalized submatrices of the Jacobi–Trudi matrix, a diagonal specialization on fifteen indeterminates reduces the obstruction to degree three for nonzero v with v² ≠ 1.
* For generalized submatrices of the original quantum matrix, four coefficients at the row and column multiset 11234 separate the target from the trace span for nonzero v ≠ 1. The test gives (1−v)/v² on the target.

The [quantum Goulden–Jackson identity of Jing, Liu and Zhang](https://arxiv.org/abs/2505.00406v1) uses another definition on repeated labels. The counterexamples concern the specific evaluation above. No classification or minimal degree claim is made.

## Reproducing the checks

From this directory with Python 3.9 or later, run

```sh
python3 -BI proofs/check_evidence.py
```

The [symbolic check](proofs/checks/hook.py) uses exact Laurent polynomials, straightens the product in both orders and checks the linear relation for traces. The [independent check](proofs/checks/independent.py) specializes to v = 2 over the rationals. It tests all 7,128 contextual relations with the relevant margins and performs exact elimination on the trace equations. It gives −1/4 on the determinant. These scripts use only the standard library. The evidence check also compares the recorded build, replay and axiom inventories with the project source names.

## Formal coverage

[Statement](proofs/lean/Immanant/Statement.lean), [StatementX](proofs/lean/Immanant/StatementX.lean) and [Variants](proofs/lean/Immanant/Variants.lean) define the two finite questions and the two coefficient conventions. The proofs verify nonmembership over the stated fields and parameters, using a functional on the free algebra modulo the contextual relations in the five-letter case. The [trace lemma](proofs/lean/Immanant/Trace.lean) derives the necessary cyclic identities from the generator rules. The reading of the literature and comparison with the tensor-space definition are written arguments.

The first [build](proofs/evidence/build.log) and [full replay](proofs/evidence/replay.log) used Lean 4.34.0. A separate [rebuild](proofs/evidence/rebuild.log) compiled all 21 Lean files from source using pinned compiled dependencies. A [per-module replay](proofs/evidence/modules.log) checked all 20 library modules against their imports. All 106 [axiom reports](proofs/evidence/axioms.log) use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

With Lean 4.34.0, Git and Lake installed, run from a clean copy to fetch the separately licensed dependencies at the revisions in [the manifest](proofs/lean/lake-manifest.json) and check the project.

```sh
cd proofs/lean
lake exe cache get
lake build Immanant
lake env lean -s 131072 Check.lean
lake env leanchecker -v Immanant
lake env leanchecker -v --fresh Immanant
```

The last command replays the entire import closure and can take substantially longer. The paper can be built independently in `paper` by running `pdflatex -no-shell-escape -halt-on-error main.tex` twice. The supplied PDF was built with Tectonic.
