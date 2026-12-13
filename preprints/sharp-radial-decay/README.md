# Sharp radial decay of power series with bounded coefficients

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, proof checking and writing. This manuscript is primarily AI-generated and has not undergone human review.

## The sequence that attains the maximum

Fix $u_0=1$ and $|u_j|\le 1$ and set $F(r)=\sum_{j\ge0}u_jr^j$. The largest possible value of $\liminf_{r\uparrow1}-(1-r)\log|F(r)|$ is $\pi^2/4$. Only $u_j=(-1)^{\lfloor\sqrt j\rfloor}$ attains it. This sequence changes sign at each positive square.

For the bias $B(\epsilon)=\epsilon F(1-\epsilon)$, the same constant is a supremum. Even the extremizing sequence has a prefactor of order $\epsilon^{-1/2}$ multiplying $e^{-\pi^2/(4\epsilon)}$. No single sequence achieves the pure exponential bound at the endpoint. The coefficients are fixed as the radius varies. The result concerns approximation to zero along the real radius.

## Reading the proof

The proof is entirely analytic. It needs no numerical certificate or formal proof software.

1. Theorem 2 relates the radial lower limit to a gap in a distributional cosine series. Gaussian moments recover that gap even from the specified discrete samples.
2. Section 3 evaluates the square-sign sequence by Poisson summation. Lemma 3.1 controls the error from trimming the Fourier tests.
3. Theorem 1 uses the first test to control nonsquares and the other tests to control the squares. Corollary 1.1 gives the exact asymptotic bias.

The earlier estimates are due to [Borwein, Erdélyi and Kós](https://people.tamu.edu/~terdelyi/papers-online/PLMS.pdf#page=13) and [Güntürk](https://arxiv.org/abs/math/0503373). The [2008 seminar summary](https://web.pdx.edu/~veerman/list08.pdf#page=13) records the question about the best constant. No priority claim is intended.

To typeset the paper, run the following from this directory in a copy with pdfLaTeX installed.

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~
