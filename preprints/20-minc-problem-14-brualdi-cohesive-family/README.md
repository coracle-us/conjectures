# Permanent minimization on Brualdi's family of faces

**Jon McBee · Version 1.0 · 11 December 2026**  
**Zenodo DOI:** [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) · **Hexagon Math:** [`hexagon:2612.01347`](https://hexagonmath.org/abs/2612.01347) *(submitted, compiling)*  
[Zenodo and complete supplement](https://doi.org/10.5281/zenodo.25108867) · [Article](main.pdf) · [LaTeX](main.tex) · [Proof map](PROOF.md)

For every \(n\ge4\), prescribe zeros on all diagonal entries except the first. Among doubly stochastic matrices with those zeros, Minc's candidate is the unique permanent minimizer. It is positive in every allowed position. Theorem 1 gives its entries, the minimum and a quantitative stability bound. The general identification of cohesive supports in Minc's Problem 14 remains open.

A second result applies to every doubly stochastic matrix. The uniform matrix is the only local minimum, permanent sublevels are connected, and the minimum on a sphere about the uniform matrix increases strictly with the radius. These statements concern the whole polytope. Monotonicity along each individual ray would be a different claim.

## Checking the computations

In this directory, with Python 3.11 or newer and assertions enabled, run

```sh
python3 -B verify/outer.py
python3 -B verify/inner_unified.py
python3 -B audit/independent_outer.py certs
python3 -B audit/verify_inner.py
python3 -B audit/outer_sanity.py certs
python3 -B audit/reject_changes.py
```

The checkers use the standard library and exact arithmetic. The first two reconstruct the finite bounds. The next two check them using different expansions. The last two exercise the formulas on nonsymmetric examples and test whether deliberately altered certificates are rejected. The [certificates](certs/) specify integer coefficients. Numerical searches helped find the squares. Only rigorous residual bounds and exact calculations enter the proof.

From the root of the extracted Zenodo supplement, `python3 -B reproduce.py` verifies the file manifest and runs all six commands. See the root README for a separate Lean build.

## Scope of verification

The Lean 4.33.1 and Mathlib development checks the formula at the candidate, first variation, strict local minimality, the two-row inequality, the single-sphere reduction, connected sublevels and strict descent to any smaller sphere. The estimates in Propositions 1.2 and 1.3 are proved in the article with the finite checks above. They are hypotheses in the Lean derivation of the global bound.

The historical candidate, the known small orders and prior work on the zero-diagonal face and matching expansions are discussed in §1.1. This is an unrefereed preprint. AI systems assisted extensively with the research, proofs, computation, formalization and writing. The article and supplement are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
