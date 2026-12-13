# Sharp leverage bounds for sparse Fourier sums

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematics, proof checking and writing. The manuscript is primarily AI-generated and has not undergone human review.

## How much does the choice of frequencies matter?

For a fixed list of $s$ distinct real angular frequencies, integrated leverage equals $s$. Here the frequencies can vary with the evaluation point. For each $x$, take the supremum of

$$
\frac{w(x)|f(x)|^2}{\int_{\mathbb R} w(t)|f(t)|^2\,dt}
$$

over nonzero sums $f$ of at most $s$ complex exponentials with real angular frequencies. Then integrate the resulting function of $x$. Require distinct frequencies to be separated by at least $\gamma\ge 0$.

- For the uniform weight on a bounded interval of positive length, the integral lies between $s$ and $192\pi s$.
- For $w(x)=e^{-|x|^a}$ and each fixed $a>0$, the integral has order $s\log(2+\min\{s^{1/a},\gamma^{-1}\})$, where $1/0=\infty$. The implied constants can depend on $a$. At scale $\sigma>0$, replacing $x$ by $x/\sigma$ in the weight replaces $\gamma$ by $\sigma\gamma$ in the estimate.

Thus the Gaussian and Laplace integrals have order $s\log(2s)$ without a gap, and order $s$ at a fixed positive gap. Theorem 1 also gives a family of arithmetic progressions that attains the weighted order and bounds the number of frequency lists needed. Theorem 2 gives matching bounds up to constants for the largest possible leverage at each row of a finite grid, allowing repeated unit nodes.

## Scope and related work

These are written analytic proofs. The leading constants and the sharp pointwise transition range remain open here. The estimates address the integrated leverage questions in [Erdélyi, Musco and Musco, Section 2](https://arxiv.org/abs/2006.07340). The manuscript credits [Totik and Varjú](https://acta.hu/download.phtml?id=2957) for the earlier endpoint order and [Zhang](https://arxiv.org/abs/2607.10501v2) for tools used in the proof.

## Typesetting

The proof uses no numerical inputs. To rebuild the paper with pdfLaTeX, run these commands from a copy of this directory.

~~~sh
cd paper
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error main.tex
done
~~~
