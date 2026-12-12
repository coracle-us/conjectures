# The extended Alon–Tarsi conjecture at odd orders p + 4

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · 12 December 2026

**Unrefereed preprint.** OpenAI Codex contributed substantially to the mathematical investigation, proofs, formalization, computational checks and manuscript preparation. The formal checks establish statements about the supplied definitions. Mathematical fidelity to the original question and originality remain open for independent assessment.

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Proof and experiment guide](proofs/README.md)

## Result and scope

For a prime \(p\ge 5\), the paper gives a test for nonvanishing of the extended Alon–Tarsi constant at \(n=p+4\). The constant is the sum of row signs times column signs over Latin squares with diagonal zero and the first row in order. The test resolves the five odd composite orders below 100 identified in [Juenemann, section 5.3](https://hexagonmath.org/pdf/2612.00953v1#page=11).

| Order | Prime | Signed count modulo the prime squared |
|---:|---:|---:|
| 51 | 47 | 940 |
| 57 | 53 | 2332 |
| 65 | 61 | 732 |
| 77 | 73 | 3723 |
| 93 | 89 | 1780 |

Neither the general extended conjecture nor the classical even-order problem is resolved here. The faster series calculation and the screen of 82,023 primes sit outside the Lean proof of the five residues. A zero in the screen leaves nonvanishing undecided.

## Review and replay

A reviewer can begin with the [original question](proofs/review/Original.md) and the [proof-free statement sheet](proofs/review/Blind.lean). The corresponding [Lean theorems](proofs/lean/PlusFour/Review.lean) prove the normalization, five cases and five residues. The [review guide](proofs/review/Read-first.md) separates these checks.

From the package root, with Elan and network access for the pinned dependencies, use the following commands for a clean build and kernel replay.

```sh
cd proofs/lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build PlusFour
lake env lean Check.lean
lake env leanchecker -v --fresh PlusFour
```

The [recorded build](proofs/evidence/build.log), [axiom reports](proofs/evidence/axioms.log) and [replay log](proofs/evidence/replay.log) cover Lean and Mathlib 4.34.0. Running the Python audit alone checks these records and scans the sources. It does not rerun Lean.

For the arithmetic tests, run from the package root using Python 3.9 or newer with assertions enabled.

```sh
cd proofs
python3 -B experiments/check.py
python3 -B experiments/regenerate.py
python3 -B experiments/audit.py
python3 -B experiments/digits.py 89
python3 -B experiments/verify_screen.py
```

These commands include three exact arithmetic evaluations through order 100, byte comparisons of 15 generated Lean files, and a check of the prime list with selected digit recomputations. For full regeneration of the optional screen, see the C++17 commands in the [proof guide](proofs/README.md).

To typeset the standalone manuscript, run Tectonic on `paper/main.tex` or run pdfLaTeX twice from the paper directory. The supplied PDF was built with Tectonic 0.17.0. No postprocessing is required.

## Attribution

The argument uses Nils Juenemann’s [signed-block method](https://hexagonmath.org/pdf/2611.01286v1) and adapts his sign argument by keeping one permutation fixed. The included [upstream Lean code](https://github.com/totallyunknown/latin-squares-lean/tree/alon-tarsi-26-v1) carries the [Apache 2.0 license](proofs/lean/LICENSE). The [notice](proofs/lean/NOTICE) identifies imported files and modifications.
