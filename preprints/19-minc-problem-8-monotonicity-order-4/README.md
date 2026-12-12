# Permanent monotonicity in order four via flags of the Birkhoff polytope

**Jon McBee · Preprint 19 · Version 1.0 · 11 December 2026**  
**Zenodo DOI:** [`10.5281/zenodo.25108864`](https://doi.org/10.5281/zenodo.25108864) · **Hexagon Math:** [`hexagon:2612.01345`](https://hexagonmath.org/abs/2612.01345) *(submitted, under review)*  
[Zenodo record and source archive](https://doi.org/10.5281/zenodo.25108864) · [Article](main.pdf) · [LaTeX](main.tex) · [Numbered proof](PROOF.md)

For every doubly stochastic matrix $A$ of order four other than the uniform matrix $J$, the permanent increases strictly on the segment from $J$ to $A$. Its derivative is positive throughout the open segment. At the outer endpoint the derivative vanishes for exactly 72 such matrices, the midpoints of two permutations differing by a four-cycle.

The main calculation proves $16\operatorname{per}A\ge \sigma_3(A)$, with $\sigma_3$ the sum of the permanents of all order-three submatrices. It uses 32,688 flags of supports up to symmetry and 45,000 terminal cones. The article gives a sharp quantitative derivative estimate and obtains strict increase also for the sums of second- and third-order subpermanents. This answers the order-four case of Minc's Problem 8.

## Verify the computation

From this directory, either of the first two calculations suffices to check the finite certificate. The third uses the Python enumeration to check the arithmetic by a sign average.

```sh
python3 -B audit/verify_flags.py
c++ -std=c++20 -O3 verify_flags.cpp -o flags && ./flags
python3 -B audit/sign_crosscheck.py
```

Python uses only the standard library. Leave assertions enabled. The [complete archive](https://doi.org/10.5281/zenodo.25108864) includes a separate Lean 4.33.1 project, a manifest and a replay driver. Lean proves selected analytic and algebraic steps. Its joint theorem on monotonicity and endpoint equality assumes Theorem 1. Sections 3–4 establish that hypothesis using the integer computations.

This is an unrefereed preprint. AI systems assisted extensively with research, proofs, checking, formalization and writing. The article is licensed under CC BY 4.0.
