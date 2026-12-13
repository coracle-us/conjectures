# Joint cancellation of polynomial amplitude drift with equal-duration pulses

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex)

## What is cancelled?

An amplitude error varies as a polynomial of degree at most $n$ over consecutive equal-duration pulses on a single qubit. Only the pulse phases can change. The result cancels every Taylor term in the error propagator through a prescribed total degree $r$, including terms that mix different polynomial coefficients.

For every fixed $r\ge1$, every integer count $N\ge\exp(C_r\log^2(n+2))$ suffices. The ideal gate can be any equatorial half-turn for odd $N$ and any vertical rotation for even $N$, up to global phase. The proof establishes existence. It gives no numerical value of $C_r$.

## Reading the argument

1. The opening section reduces the first-order problem to vanishing moments. For comparison, the [effective bound](https://doi.org/10.5281/zenodo.25157580) suffices at every odd length $N\ge32(n+1)^2$. The [sharp multiplicity theorem](https://zenodo.org/records/25158038) implies that the minimum odd count is asymptotic to $4(n+1)^2/\pi^2$ as $n$ grows.
2. The main argument uses logarithmic coordinates, moment cancellation and a correction of the phases. The higher-order existence bound is independent of the sharp asymptotic result.
3. The final section bounds the error when the actual drift is approximated by a polynomial. The model excludes detuning, gaps and noise along other axes. The article treats idealized mathematical control. No hardware performance is claimed.

See [Su, Bruinsma and Campbell](https://arxiv.org/abs/2108.04726) for the first-order problem and [Jiang and Imambekov](https://arxiv.org/abs/1104.5021) for a distinct instantaneous-control model.

## Verification and disclosure

The general claims rely on written proofs. Finite examples served as checks during proof development. No proof assistant or experiment is needed to read the argument, and no formal or experimental verification is claimed. To rebuild the article, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times from `paper`.

This is an unrefereed preprint. OpenAI Codex contributed extensively to the mathematics, checks and writing. The text is primarily AI-generated and has not undergone human review.
