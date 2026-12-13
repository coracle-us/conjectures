# A zero of high multiplicity for polynomials with unimodular coefficients

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Lean proof guide](proofs/lean/README.md) · [Replay log](proofs/lean/CLEAN.log)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, formalization, checking and writing. The manuscript is primarily AI-generated and has not undergone human review.

## The question

How many times can a polynomial vanish at 1 when every coefficient has absolute value one? This is Problem 3 in [Erdélyi’s published chapter](https://doi.org/10.1007/978-3-030-60622-0_9) and Problem 2.4 in [his manuscript](https://people.tamu.edu/~terdelyi/papers-online/ATAI.pdf#page=6).

Write $N$ for the number of coefficients. For every $N \ge 1$ and integer $m \ge 0$ with $N \ge 32m^2$, one can attain multiplicity at least $m$ with all coefficients of modulus one and the coefficient of $X^j$ within $1/3$ of $i^j$. For example, every length from 3,200 onward permits multiplicity at least ten. This lower bound and the classical upper bound give square-root growth for the maximum multiplicity. The coefficients can range over the complex unit circle. The paper leaves the sign and ternary problems separate.

## Scope of the proof

Lean 4.33.1 verifies the [polynomial construction](proofs/lean/PhaseOne/Theorem.lean), an [elementary upper estimate](proofs/lean/PhaseOne/Upper.lean) and the [attainment and growth of the maximum](proofs/lean/PhaseOne/Maximum.lean). In particular the maximum $M$ satisfies $M^2 < 6N$ and $N < 32(M+1)^2$. The sharper classical upper estimate, algebraicity, local regularity and genericity, the bit complexity estimate and the application to first-order drift conditions rely on written proofs.

## Reproducing the checks

From this directory, run the following with Python 3.10 or later.

```sh
python3 -B proofs/check_evidence.py
```

The script checks 20 input digests against both recorded Lean runs. Using exact arithmetic it checks the contraction constants and tests the weighted energies, orthogonality and endpoint formulas at lengths 1 through 64 for degrees below nine. These finite tests supplement the general proofs.

For a fresh build and kernel replay use Lean 4.33.1 with Lake, Git and an absolute path `PACKAGES` to the populated Lake package cache. Match the revisions in the [manifest](proofs/lean/lake-manifest.json), including Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The [checker](proofs/lean/check.py) reads normal Git checkouts with version 2 or 3 indexes and uses the installed toolchain and cached dependencies. Third-party dependencies are distributed separately under their own terms. Run this in a clean copy.

```sh
cd proofs/lean
mkdir -p .lake
ln -s "${PACKAGES:?Set PACKAGES to the full path of the dependency cache}" .lake/packages
python3 -B check.py --fresh-source
```

A successful replay reports 16 modules, 241 constants and 198 theorem constants. The axiom union consists of `propext`, `Classical.choice` and `Quot.sound`.

The PDF was built with Tectonic. For an independent build, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in the `paper` directory.
