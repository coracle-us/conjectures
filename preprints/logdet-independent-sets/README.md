# Independent sets from principal log determinants

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

This formal supplement shows how to convert an approximate solution of a principal log-determinant problem into an independent set with the same approximation factor. Jon McBee directed the research. OpenAI Codex generated the proofs and text. No human verification or peer review is claimed.

## The transfer

Let $G$ be a finite simple graph on $n$ vertices, let $A$ be its adjacency matrix and let $\alpha(G)$ be its independence number. Put

$$
t=\frac{1}{n+2},\qquad d=\frac{1}{1-t^2},\qquad L=d(I-tA).
$$

For a vertex subset $S$, let $L_S$ denote the principal submatrix indexed by $S$. Set $f(S)=\log\det L_S$, with $f(\varnothing)=0$. Then $L$ is rational and positive definite. Every maximal independent set $T$ of the induced graph $G[S]$ satisfies

$$
f(S)\le |T|\log d,\qquad \max_B f(B)=\alpha(G)\log d.
$$

Consequently, if a returned subset $S$ satisfies $\max_B f(B)\le C f(S)$ with $C\ge 1$, one greedy pass through the vertices of $S$ produces an independent set $T$ with $\alpha(G)\le C|T|$. The construction has one matrix row per vertex.

## Why the scale matters

The matrix is symmetric with strictly dominant positive diagonal since $t\deg(i)<1$ at every vertex. Start with $L_T=dI$. Append the remaining vertices of $S$ in any order. Maximality ensures that each new vertex already has a neighbor $j$ in $T$. If $D$ is the current principal submatrix and $b$ is the new column above the diagonal, then $b_j=-dt$. The Schur complement gives the multiplier for the determinant,

$$
d-b^\top D^{-1}b
=\min_z\left(d-2z^\top b+z^\top Dz\right)
\le d(1-t^2)=1,
$$

by testing $z=-t e_j$. Thus $\det L_S\le d^{|T|}$. A maximum independent set attains $d^{\alpha(G)}$. Taking logarithms proves both claims because $\log d>0$.

The distinction between positive definite inputs and nonnegative objective values matters here. On the complete graph on four vertices, the full matrix has eigenvalues $18/35$ once and $6/5$ three times. Its determinant is $3888/4375<1$, so the log determinant is negative. The empty subset still gives zero. This example is a calculation in the text.

## Proof map and scope

- [Spectrum.lean](Spectrum.lean) and [Minors.lean](Minors.lean) give positivity and the principal-minor step.
- [GraphBound.lean](GraphBound.lean) uses an independent set that covers the remaining vertices. [Reduction.lean](Reduction.lean) proves the optimum and the transfer.
- [Postprocess.lean](Postprocess.lean) proves the greedy guarantee and assembles the result in `LogDet.reduction`.
- [Fixed.lean](Fixed.lean) supplies separate fixed-cardinality bounds. [KernelLogDet.lean](KernelLogDet.lean) lists the statements checked for dependencies on axioms.

The theorem concerns a returned subset for unrestricted log-determinant maximization. It gives no transfer from an estimate of the optimum alone. The formal claim excludes running time, bit complexity, computational hardness, complexity-class membership and any variant requiring all log determinants to be nonnegative.

For background, see [Ohsaka, Section 3](https://jair.org/index.php/jair/article/download/13288/26773#page=14) on log-determinant maximization, [Ko, Lee and Queyranne](https://doi.org/10.1287/opre.43.4.684) on maximum entropy sampling and [Kulesza and Taskar, Theorem 2.8](https://www.alexkulesza.com/pubs/dpps_fnt12.pdf#page=32) for a related overlap penalty in determinant maximization. We make no priority claim.

## Reproduction

Use Lean 4.33.1 and mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. Point PKGROOT to the packages directory of a project where that mathlib version is already compiled. From this directory run

~~~sh
PKGROOT="$HOME/math-project/.lake/packages" bash checkLogDet.sh --replay
~~~

The script compiles seven modules with warnings treated as errors, reports the axioms used by 17 statements and runs a fresh kernel replay on the final module. The reports use only propext, Classical.choice and Quot.sound.

The original code uses the [MIT license](LICENSE). The exposition uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Dependencies retain their respective licenses.
