# Any pair can carry the entanglement

Jon McBee · [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470) · 12 December 2026 · Unrefereed preprint

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Exact calculations](proofs/verify/pairs.py) · [Lean project](proofs/lean/PairThresholds.lean)

## Result and scope

For every number of qubits n ≥ 3, the same state Rₙ(3/2) admits a decomposition for each choice of two sites in which entanglement is allowed only within that pair. The decomposition may change with the choice. The state is entangled, lies in the interior of every partition separability set except full separability and has strictly positive partial transposes. Every proper marginal, including each two-site marginal, is maximally mixed.

Theorem 1 gives the exact threshold along this line for a prescribed pair. The two distances in cyclic order enter through a two-by-two eigenvalue. Neighbors are the most restrictive choice. The minimum threshold over all pairs and sizes is 21/(6 + √57) at n = 4. Section 5 treats the exposed rays at the two fully separable endpoints. Section 6 transfers the thresholds to a matched family in higher local dimensions. Statements about strict positivity and maximally mixed marginals refer to the qubit construction.

[Hildebrand](https://arxiv.org/abs/quant-ph/0702040) already gives the scalar tensor. [Eggeling and Werner](https://arxiv.org/abs/quant-ph/0010096) give the three-site thresholds. The focus here is the distance dependence at larger sizes, the sharp minimum and the unrestricted supporting rays. The proofs do not require access to the companion drafts.

## Exact reproduction

Run these commands from the extracted directory with Python 3.11 or later. They use the standard library.

```sh
python3 -B proofs/check_evidence.py
python3 -B proofs/verify/pairs.py 4 --pair 0 2
python3 -B proofs/verify/pairs.py 4 --pair 0 1 --terms
```

The first command regenerates [the suite](proofs/certs/pairs.json) and [the four-site decomposition](proofs/certs/pairs4.json) byte for byte. It checks row sums, positive blocks, threshold bounds through 66 sites, all cyclic gap choices through seven sites for the decomposition and derivative constraints through seven sites. It also matches the input hashes and module names in the [prior Lean log](proofs/lean/AUDIT.log). The other commands use zero-based site indices. The term list grows exponentially with the number of sites.

## Formal coverage

| Result | Lean entry point |
|---|---|
| Block gauge and its two optimizations | [GaugeStrong](proofs/lean/GaugeStrong.lean), `strong_duality` |
| Full and prescribed-pair thresholds for normalized factors | [PairThresholds](proofs/lean/PairThresholds.lean), `singleton_normalized`, `prescribed_normalized` |
| Common threshold and extremal pair | [ThresholdJoint](proofs/lean/ThresholdJoint.lean), `simultaneous`, and [ThresholdCounts](proofs/lean/ThresholdCounts.lean), `exact_adjacent`, `exact_minimum` |
| A single entangled state permitting every pair | [PairThresholds](proofs/lean/PairThresholds.lean), `ultimate` |

The finite checks supplement the proofs. The paper's supporting-ray and dimension-transfer arguments require mathematical review. No end-to-end formalization of the article is claimed.

To run a fresh build and kernel replay, use Lean 4.33.1 with the [locked dependencies](proofs/lean/lake-manifest.json), including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Git, elan and access to dependencies are required for an uncached build.

```sh
cd proofs/lean
lake exe cache get
python3 -B check.py
```

The earlier replay covered all 67 project modules. The reported axiom union was `propext`, `Classical.choice` and `Quot.sound`. The lightweight certificate check verifies the earlier log against the supplied files. Only the last command sequence performs the Lean replay. Third-party Lean dependencies are fetched separately under their own licenses.

## Manuscript

Run pdfLaTeX twice on main.tex in the paper directory. The supplied PDF was built with Tectonic. OpenAI Codex contributed substantially to the mathematics, computations, Lean development, verification and writing. The manuscript has not undergone independent human peer review.

## Independent matrix calculation

Run `python3 -B proofs/check_pauli.py` for a small separate calculation from the Pauli word definition. It constructs the states at parameter 3/2 for n from 3 to 6 and checks maximally mixed proper marginals by tracing out each single site. Exact fraction-free elimination checks positive definiteness of the states and all 56 inequivalent partial transposes. This test does not establish the separable decompositions.
