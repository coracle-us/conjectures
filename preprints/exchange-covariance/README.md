# A sharp covariance bound from a single matroid basis exchange

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 13, 2026

[Manuscript](manuscript.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](proofs/lean/Covariance.lean) · [Exact finite checks](proofs/checks/audit.py)

**Unrefereed preprint.** OpenAI Codex contributed extensively to mathematical research, formalization, computation and writing. This preprint is primarily AI-generated and has not undergone human review.

## What one exchange tells us

Sample a basis of a finite matroid with probability proportional to the product of its nonnegative element weights. Suppose a sampled basis admits an exchange of two fixed elements in either direction with probability 4%. Then the absolute covariance of their inclusion indicators is at most 0.01. Theorem 1 gives this bound in general, with the sharp factor 1/4, and a stronger estimate when the two directions have different probabilities.

The one-sided input comes from equation (4) of [Exchange inequalities and the correlation constants of fields](https://doi.org/10.5281/zenodo.25132487). The other side follows by composing marked matroids in series, using a positively correlated pair from the Divoux–Wang family. This result leaves the optimal universal odds ratio open.

## Proof coverage

- [Covariance.lean](proofs/lean/Covariance.lean) proves both inequalities of Theorem 1 in `Corr.exchange_cov` for nonnegative weights with positive total basis mass. [Probability.lean](proofs/lean/Probability.lean) specifies the probability space and the directed events.
- [Hellinger.lean](proofs/lean/Hellinger.lean) proves `Corr.root_exchange` directly for the full weighted counts. Setting both marked weights to one gives Theorem 2.
- [Support.lean](proofs/lean/Support.lean) uses the earlier exchange argument. [Join.lean](proofs/lean/Join.lean) and [Signature.lean](proofs/lean/Signature.lean) construct the joined matroid and count its bases and common completions. [Detector.lean](proofs/lean/Detector.lean) and [Amplify.lean](proofs/lean/Amplify.lean) use reversal and doubling to prove the reverse inequality.
- The manuscript gives a different rescaling argument. The balancing formula, the consequence (3) and the sharpness example are written proofs. The code includes the earlier exchange modules needed for a self-contained replay against Mathlib.

## Reproduction

From this directory, run the following with Python 3.10 or later and assertions enabled. No third-party Python packages are required.

```sh
python3 -B -Werror proofs/checks/audit.py > observed.txt
diff -u proofs/checks/expected.txt observed.txt
```

The script checks all 4,302 labelled matroids on 2 through 6 elements, all unordered pairs at unit weights and one seeded positive integer draw per pair. It tests the root and probability inequalities by exact integer arithmetic in 123,252 cases. For the first pair of labels on up to five elements, it also forms all 13,689 ordered products of the 117 matroids with four positive cells. It checks exchange, uniqueness and the five counts on these products.

For the Lean replay use Lean 4.33.1 with `leanchecker` and Git on the path. Set `PKGROOT` to the absolute path of a populated Lake packages directory with the compiled [dependencies](proofs/lean/dependencies.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Dependencies are supplied separately under their own licenses.

```sh
export PKGROOT=/absolute/path/to/.lake/packages
bash proofs/lean/checkOverlap.sh --replay
```

This builds 32 local modules in a new directory under `proofs/lean`, checks the declarations in [KernelOverlap.lean](proofs/lean/KernelOverlap.lean), and invokes a fresh kernel replay of `Covariance`. The 18 axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.

The supplied PDF was typeset by Tectonic. Alternatively, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice from the `paper` directory.

