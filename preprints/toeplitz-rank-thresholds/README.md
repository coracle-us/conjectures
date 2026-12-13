# Sharp rank thresholds for multilevel Toeplitz matrices

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Lean proof guide](proofs/lean/README.md) · [Kernel replay](proofs/lean/REPLAY.log)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, formalization, computation and writing. The manuscript is primarily AI-generated and has not undergone human review.

## When can a representing measure fail?

Take positive integers $m_1,\dots,m_k$ and the rectangular grid $0 \le p_i \le m_i$. For positive semidefinite multilevel Toeplitz matrices on this grid, the smallest rank at which a positive representing measure can fail is the minimum of two sets of numbers.

- For each pair $i<j$ with both degrees at least two, take $2(m_i+m_j)-2$.
- For every triple $i<j<\ell$, take $2(m_i+m_j+m_\ell)-2$.

If both sets are empty, every rank works. At any rank below this threshold, there is a positive Vandermonde decomposition with exactly as many atoms as the rank. For degrees $(3,2,2)$, rank five always works and rank six can fail.

[Qian and Zhang, version 1](https://arxiv.org/pdf/2611.24473v1#page=33) proposed the formula, gave upper constructions and proved several cases. The result supplies the general lower bound in their discussion item 4. The two-coordinate lower bound for degrees at least two follows from [Blekherman, Sinn and Velasco, Example 6.18](https://arxiv.org/pdf/1607.03551#page=25). For another rank range with uniqueness see [Yang, Xie and Stoica](https://arxiv.org/abs/1505.02510). This paper makes no general uniqueness claim.

## What is verified?

Lean 4.33.1 covers [decomposition below the threshold](proofs/lean/Pencils.lean), [sharpness](proofs/lean/Pencils/Exact.lean), [range and extremality tests](proofs/lean/Pencils/Endpoint.lean), [strict separation on the torus](proofs/lean/Pencils/Separation.lean) and [the real polynomial result](proofs/lean/Pencils/Positivstellensatz.lean). The support box on analytic factors matters on the torus. See [Dritschel and Rovnyak, Theorem 5.1](https://arxiv.org/abs/0903.3639) for the unrestricted result. The real polynomial statement excludes sums of squares of arbitrary degrees.

The classification of the active coordinates at first failure, the three-coordinate normal form and the explicit rational positivity margin use written arguments. The localization result concerns only the first failing rank.

## Reproduction

From this directory, run the following with Python 3.11 or later and assertions enabled.

```sh
python3 -B proofs/check_evidence.py
```

This verifies 95 input digests in each of three recorded Lean runs and compares six exact computations with the archived JSON certificates. The [sharpness examples](proofs/verify/pencils.py) and [strict separation tests](proofs/verify/strictdual.py) share construction code. Neither finite computation suffices to prove the general rank theorem. To display the full moment or separator data for individual examples, use the following commands.

```sh
python3 -B -W error proofs/verify/pencils.py 3 2 1 --moments
python3 -B -W error proofs/verify/pencils.py 5 1 1 --moments
python3 -B -W error proofs/verify/strictdual.py 3 2 --full
python3 -B -W error proofs/verify/strictdual.py 3 1 1 --full
```

For a fresh Lean build, follow the [replay instructions](proofs/lean/README.md) in a clean copy. The toolchain and third-party dependencies are distributed separately. The PDF was built with Tectonic. To compile it independently, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice from the `paper` directory.
