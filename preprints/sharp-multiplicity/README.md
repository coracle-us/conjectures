# The sharp multiplicity at one for polynomials with unimodular coefficients

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematics, proof checking and writing. The manuscript is primarily AI-generated and has not undergone human review.

## How many derivatives can vanish at one?

Let $M(N)$ denote the maximum multiplicity of a zero at one for a polynomial with $N$ complex coefficients of modulus one. Let $M_*(N)$ allow the other coefficients to lie in the closed unit disk while the constant term still has modulus one. Then

$$
\lim_{N\to\infty}\frac{M(N)}{\sqrt N}
=\lim_{N\to\infty}\frac{M_*(N)}{\sqrt N}=\frac{\pi}{2}.
$$

In fact $M_*(N)<(\pi/2)\sqrt N$ for all sufficiently large $N$. After normalization at either end of a nearly maximizing unimodular polynomial, each fixed coefficient tends to $(-1)^{\lfloor\sqrt j\rfloor}$ at distance $j$ from that end.

For any nonreal unit ratio $\xi$, the least total squared change from $(\xi^j)_{j=0}^{N-1}$ needed to impose order at least $m$ has a limit when $m^2/N\to a<\infty$. The limit is twice the one-sided cost in Theorem 2 and is finite exactly when $a<\pi^2/4$.

## Scope and related work

These are written proofs. The sharp asymptotic results have no formal verification, effective starting length or matching construction restricted to signs.

- [Erdélyi, Problem 3](https://doi.org/10.1007/978-3-030-60622-0_9) appears as [Problem 2.4 in the author manuscript](https://people.tamu.edu/~terdelyi/papers-online/ATAI.pdf#page=6).
- The [effective construction](https://doi.org/10.5281/zenodo.25157580) gives order at least $m$ at every length $N\ge32m^2$. Its Lean proof concerns that separate result.
- The [radial decay paper](https://doi.org/10.5281/zenodo.25157714) identifies the same sequence of square signs for a fixed power series.

The proof uses no numerical inputs. To reproduce the typesetting in a copy, run the following from this directory with pdfLaTeX installed.

~~~sh
cd paper
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error main.tex
done
~~~
