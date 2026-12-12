# The stable divisor of signed edge colorings and its first width

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · 12 December 2026

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Proof and verification guide](proofs/README.md)

**Unrefereed preprint.** OpenAI Codex contributed substantially to the mathematical arguments, formalization, computational checks and manuscript preparation. Priority, the graph and lattice interpretations, and the scope of the formal statements warrant independent assessment.

## The question

Fix the degree of a regular bipartite multigraph with labeled edges and vary the number of vertices on each side, called the width. How soon does the greatest common divisor of the signed edge-coloring counts stabilize?

[Ercan, Theorem 13](https://arxiv.org/pdf/2612.11136v1#page=14) gives eventual constancy. This paper gives a formula for each prime exponent and finds the first simultaneous width. For degree \(r\ge2\), that width is \(r-1+v_2((r-1)!)\). For example, in degree six the normalized gcd reaches 6,144 at width eight for the first time. For degree one the gcd is always one.

The arithmetic result concerns all divided coefficients of a determinant power collectively. It leaves nonvanishing of the individual Latin coefficient open. The first width for multigraphs need not be the first for simple graphs. The normalization for the graph count divides the integer by \(r!\), whereas the Specht Gram content uses the entire integer.

## Reproduction

Use Python 3.10 or newer with assertions enabled, from the package root.

```sh
python3 -B proofs/experiments/audit.py
python3 -B proofs/experiments/direct.py
```

The [audit](proofs/experiments/audit.py) compares 56 file fingerprints and the recorded 45 axiom checks. It reruns the recurrence and finite calculations and compares their complete outputs with the included transcripts. The [independent small cases](proofs/experiments/direct.py) use the Leibniz expansion to compute 28 gcds directly. They cover widths one through three at degrees one through eight, plus width four at degrees one through four.

The [formal theorem](proofs/lean/Rect/StableReview.lean) proves the arithmetic statement in [StableContent.lean](proofs/review/StableContent.lean). For the original formulation and separate statement review, start with the [review guide](proofs/review/Read-first.md). For a new Lean run, start from a clean copy with Elan and the locked dependencies available.

```sh
cd proofs/lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build Rect
lake env lean Check.lean
lake env leanchecker -v --fresh Rect
```

The archived [build](proofs/evidence/build.log), [axiom output](proofs/evidence/axioms.log) and [kernel replay](proofs/evidence/replay.log) concern the earlier formal run. The calculations through degree 15 rely on separate written reductions in the final two pages of the manuscript. The Python checks cannot verify those reductions.

The included Lean modules from Nils Juenemann carry the [Apache 2.0 license](proofs/lean/LICENSE). The [notice](proofs/lean/NOTICE) identifies the source revision and adaptations. To rebuild the PDF, run Tectonic on the [standalone source](paper/main.tex) or run pdfLaTeX twice from the paper directory.
