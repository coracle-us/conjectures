# Exponential fibers of hypertree cross-ratios and restricted singlet measurements

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 12, 2026

[Manuscript](manuscript.pdf) · [LaTeX](paper/main.tex) · [Formal counterexample](proofs/lean/README.md) · [Exact fiber](proofs/lean/exact/README.md)

**Unrefereed preprint.** OpenAI Codex contributed extensively to the mathematical arguments, formalization, computation and writing. This preprint is primarily AI-generated and has not undergone human review.

## What the measurements miss

Two configurations of 17 labeled points have identical graphical cross-ratios on an irreducible hypertree. An unrestricted cross-ratio is 3/4 for one configuration and 6/7 for the other. This gives a counterexample to Conjecture 8.6 of [Graphical scattering equations, version 3](https://arxiv.org/abs/2511.07316v3). The example is compatible with generic injectivity. We make no claim that 17 is minimal.

The written argument constructs examples on 18k + 4 labels with exactly 2ᵏ points in one specified fiber for each positive integer k. For products of qubit spinors with pairwise distinct projective classes, two copies suffice to read every graphical cross-ratio via coherent singlet pairings. These restricted measurements can miss the entire ambiguity even at arbitrary multiplicities. Disjoint three-site observables recover the individual choices with a uniform bias.

## What Lean covers

Lean 4.33.1 verifies irreducibility of the 17- and 22-label tables. It proves that the specified 17-label fiber consists of exactly two complex points with rational representatives, up to a common invertible transformation and separate column scalings. Generic injectivity, scheme structure, the glued family and the quantum results rely on the written arguments.

## Reproducing the checks

From this directory with Python 3.11 or later, run the following command.

```sh
python3 -B proofs/check_evidence.py
```

It runs [the integer calculation](proofs/verify/hypertree.py) and [an independent calculation](proofs/verify/independent.py) and compares their outputs with the [certificate](proofs/certs/hypertree.json) and [control results](proofs/certs/independent.log). The independent calculation also tests some extensions beyond the manuscript. The same command verifies the source inventories and recorded replay coverage for 17 Lean modules.

For a fresh kernel replay, set `PACKAGES` to the absolute path of a populated Lake packages directory, including compiled dependencies at the revisions in the [manifest](proofs/lean/lake-manifest.json). The pinned Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. These third-party packages retain their own licenses and are supplied separately. With Lean 4.33.1 and Git on the path, run from a clean copy.

```sh
for layer in proofs/lean proofs/lean/exact
do
  (
    cd "$layer" &&
    mkdir -p .lake &&
    ln -s "$PACKAGES" .lake/packages &&
    python3 -B check.py
  ) || exit 1
done
```

The supplied manuscript was built with Tectonic. To compile it independently from the `paper` directory, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice.
