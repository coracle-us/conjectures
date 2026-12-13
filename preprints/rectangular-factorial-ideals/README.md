# Rectangular quantum factorial ideals and an obstruction to diagonalization

Jon McBee · Independent Researcher, Coracle · December 13, 2026

[Preprint](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Formal statements](proofs/lean/Quantum/Statement.lean) · [Proofs](proofs/lean/Quantum/Result.lean)

A matrix can fail to admit any diagonal form even if its elementary divisors need not be ordered. The paper gives a test for pairs of matrices over the integral Laurent polynomial ring. It uses both entry ideals and a complementary product identity. The calculation of the localized quantum factorial ideal is independent of the matrix assumptions.

For a prime $p$ with $p<r<2p$ and $r\le m$, set $x=1+Q$ and $y=\Phi_{2p}(Q)$. At the prime $(p,1+Q)$ the ideal in equation (1) of the paper has generators

$$
x^{\lfloor r^2/4\rfloor+k(m-r+k)}y^{r-p-k},
\qquad 0\le k\le r-p .
$$

For example, $r=m=3$ and $p=2$ give $x^2(1+Q^2,x)$. Reducing modulo the second cyclotomic factor in the formula forces a surviving entry of the first diagonal form to contain more factors of $x$ than the complementary product permits.

## Scope

The entry-ideal conditions for a specific pair of integral Specht forms remain a separate question. The paper makes no such identification. [Künzer and Mathas, Proposition 5.9 and Example 7.1](https://arxiv.org/abs/math/0309426) give the motivating product identity and a previous example of failure of diagonal equivalence.

## Reproduction

Use Lean 4.34.0 with the dependencies pinned by the included Lake manifest. From the directory containing this guide, run

~~~sh
cd proofs/lean
lake exe cache get
lake build Quantum
lake env lean Check.lean
lake env leanchecker -v --fresh Quantum
~~~

The [115 axiom reports](proofs/evidence/axioms.log) use only propext, Classical.choice and Quot.sound. Each label below is in the Quantum namespace. The local polynomial variable in the code is $T=-Q$.

| Result | Lean endpoint |
|---|---|
| Primality of the localization center | sheet_center |
| Explicit local ideal | formula |
| Conditional local matrix obstruction | localized |
| Conditional Laurent polynomial obstruction | integral |

As a finite check, run the following from the directory containing this guide.

~~~sh
python3 -I -B proofs/check_counts.py
~~~

The script expands the factors for 45,754 weak compositions and checks the complementary bound at 25,152 parameter triples. The Lean proofs are independent of these computations. To rebuild the PDF run pdfLaTeX three times on main.tex from the paper directory with shell escape disabled.

OpenAI Codex contributed extensively to mathematical research, formal proofs, checks and drafting. The text is primarily AI-generated. This unrefereed preprint makes no claim of human verification or peer review.
