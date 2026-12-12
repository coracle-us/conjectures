# Separable on every cut, with exactly r unentangled particles

Jon McBee · [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470) · 12 December 2026 · Unrefereed preprint

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Exact calculations](proofs/verify/boundary.py) · [Formal proof guide](proofs/lean/README.md)

OpenAI Codex contributed extensively to the mathematics, formalization, computation and writing. The manuscript is primarily AI-generated and has not undergone human review.

## The question

Can a state be separable across every bipartition, yet admit no decomposition in which every term leaves two or more sites unentangled? For four sites of local dimension three, Theorem 1 gives such an example. It admits each pairing separately and every cut isolating a single site. A mixture in which just one pair in each term can be entangled fails, even when that pair can vary. Every proper marginal is fully separable.

In general take n ≥ 3 sites, local dimension d ≥ n − 1 and 1 ≤ r ≤ n − 2. A list of partitions specifies which block products may appear in an ensemble. The paper constructs a rational Werner state that admits such an ensemble exactly when some partition on the list has at most r singleton blocks. The count r is the largest number of singleton sites one can guarantee per term. Their identities can change. One observable separates the constructed state from all forbidden mixtures. Section 7 describes how successive rules emerge as white noise increases.

[Eggeling and Werner](https://arxiv.org/abs/quant-ph/0010096) treat the three-site problem. [Xing et al.](https://arxiv.org/abs/2306.12856) study the number of isolated particles. [Any pair can carry the entanglement](https://doi.org/10.5281/zenodo.25132536) gives the r = n − 2 partition rule on qubits. [Which partial separability classes exist?](https://doi.org/10.5281/zenodo.25132545) treats the broader question without imposing collective unitary invariance. The focus here is the full family of singleton rules within the Werner states and the successive noise thresholds.

## Reproduce the finite checks

Run the following in the extracted project directory using Python 3.11 or newer. The checks use only the standard library and need no network access.

```sh
python3 -B proofs/check_evidence.py
```

- [The rational verifier](proofs/verify/boundary.py) regenerates [the data](proofs/certs/boundary.json) byte for byte. The suite covers 42 choices of n, d, r with 3 ≤ n ≤ 8 and d in {n − 1, n + 1}. It checks permutation readings through six sites and includes the four-site example. Direct contractions at six sites are sampled.
- [Matrix-unit checks](proofs/verify/matrix_units.py) test the linear identity in six small systems with 467,611 matrix units in total. They also check four pair configurations and 55 choices of n and r for the circuits, step, noise and parity.
- [Sharpness checks](proofs/verify/sharpness.py) evaluate 84 exact examples including the all-singleton endpoints.
- [The inventory](proofs/lean/inventory.py) compares 183 input hashes against 13 prior Lean replay logs. It checks the recorded declaration counts, axiom reports and replay outcomes. A fresh kernel replay requires the separate steps below.

For a state expansion or a single permutation reading, use one-based indices as in these examples.

```sh
python3 -B proofs/verify/boundary.py 4 3 1 --state
python3 -B proofs/verify/boundary.py 5 4 2 --reading 1,3,2,4,5
```

## Formal scope and replay

The [formal proof guide](proofs/lean/README.md) links each layer. The key entry points are `WBBoundary.Rational.main` for the normalized existence theorem, `WBBoundary.Attainment.all_orders` for two-sided power bounds including finite intersections, and `WBBoundary.Intervals.all_rules` for the common line and successive intervals. The formal development uses a sufficiently small rational step. The paper's particular numerical step, some auxiliary estimates, algebraicity and values of leading constants, and the conic image in Section 8 rely on written arguments.

The recorded checks cover 131 Lean modules and 1,462 theorem constants, with axiom union `propext`, `Classical.choice` and `Quot.sound`. To rerun them, use Lean 4.33.1 and a prepared Mathlib cache at revision `0df444a360eaa60ab8c11dca51a86af692955474`, including built dependencies. Substitute the absolute path to the directory containing the mathlib package. The [replay script](proofs/lean/verify.sh) creates links to that cache and checks all 13 layers in order.

```sh
cd proofs/lean
PACKAGES=/absolute/path/to/.lake/packages sh verify.sh
```

To rebuild the manuscript, run pdfLaTeX twice on main.tex in the paper directory. The supplied PDF was generated with Tectonic. The mathematical development includes eight dispersion modules shared with an earlier project by the author. External Lean dependencies retain their respective licenses and are supplied separately.
