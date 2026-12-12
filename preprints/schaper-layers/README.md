# Three vanishing Schaper layers for odd primes

**Jon McBee** · Independent Researcher, Coracle · [ORCID](https://orcid.org/0009-0000-7524-4470)  
12 December 2026 · Unrefereed preprint

[Manuscript](manuscript.pdf) · [LaTeX source](paper/main.tex) · [Question](proofs/review/Original.md) · [Review instructions](proofs/review/Readers.md) · [Worked examples](proofs/examples.md)

**AI disclosure.** OpenAI Codex contributed extensively to the mathematical research, proof development, Lean formalization, verification scripts and writing. This package makes no claim of independent human review or established priority.

## Claim and scope

Jolliffe and Martin gave five necessary conditions, taken as alternatives, for a partition to have Schaper number at least three at an odd prime. They conjectured the converse. This manuscript presents a proof of sufficiency for each alternative using the integral Specht form and its reductions. Its key step combines alternating sums over matchings with a cofactor identity for third derivatives after column removal.

For the last family in their concluding remark, let $p$ be an odd prime and $a,b,c$ nonnegative integers satisfying $a,b<p$ and $a+b+c=3p-2$. The additional claim gives the exact Schaper number of $(5^a,4^b,3^c)$ as three if $c<2p$ and four if $c\\ge 2p$. It also gives the largest exponent of $p$ dividing every integral pairing. No general Latin-square nonvanishing result follows.

| Target | Formal statement | Proof |
|---|---|---|
| Jolliffe–Martin Conjecture 4.2, all five alternatives | [Conjecture42](proofs/review/Question.lean) | [Schaper.conjecture42](proofs/lean/Schaper/Review.lean) |
| Family in the final remark | [RemainingFamily](proofs/review/Question.lean) | [Schaper.remaining](proofs/lean/Schaper/Review.lean) |
| [Exact threshold](proofs/review/Strengthening.md) for this family | [Threshold](proofs/review/ExactQuestion.lean) | [Schaper.threshold](proofs/lean/Schaper/ExactReview.lean) |

For comparison use [Jolliffe and Martin, Quarterly Journal of Mathematics 73 (2022)](https://doi.org/10.1093/qmath/haab023), Theorem 4.1, Conjecture 4.2 and the final remark on pp. 143, 146 and 148. The [preprint](https://arxiv.org/abs/2009.07617) numbers these Theorem 17 and Conjecture 18. The necessity direction belongs to Jolliffe and Martin. Fayers's signed graph interpretation and column-removal comparison appear in [Proposition 3.6 and Theorem 3.7](https://webspace.maths.qmul.ac.uk/m.fayers/papers/specht3.pdf#page=9). Section 10 of the manuscript discusses other sources.

## Reproduce the checks

Run commands from the package root. The fast checks require Python 3.9 or later with assertions enabled, using only its standard library.

```sh
python3 -B proofs/experiments/audit.py
python3 -B proofs/experiments/pairs.py
python3 -B proofs/experiments/flagcheck.py
```

The audit compares the review sheets with the Lean definitions, inspects the archived transcripts and scans 59 Lean source files for disallowed constructs. The pairing examples give 110592 and −23224320, with respective 3-adic valuations three and four. The last script evaluates 1,152 signed third-minor identities by integer arithmetic. These tests use no proof oracle. They check examples and transcript consistency. Replay the proofs separately.

With [elan](https://github.com/leanprover/elan), the pinned project uses Lean 4.34.0 and Mathlib v4.34.0. Provisioning the toolchain and dependencies normally needs network access. Use a new copy for a clean build.

```sh
cd proofs/lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build Schaper
lake env lean Check.lean
lake env leanchecker -v --fresh Schaper
```

Reference evidence from the frozen proof sources includes the [build](proofs/evidence/build.log), [types and axioms](proofs/evidence/axioms.log), [fresh replay](proofs/evidence/replay.log) and [transcript audit](proofs/evidence/audit.log). The 227 named declarations use only axioms from the set `propext`, `Classical.choice`, `Quot.sound`. The packaging pass repeated the Python checks only. Independent readers should compare the theorem statements against the original paper and check the written proof separately.

## Build the paper and trace the sources

The paper has no external figures or bibliography files. From the package root, run `cd paper` and compile `main.tex` twice with pdfLaTeX or once with Tectonic. The supplied PDF was built with Tectonic 0.17.0. No PDF postprocessing is needed.

Eight modules in [AlonTarsiConstants](proofs/lean/AlonTarsiConstants/) come from Nils Juenemann's project under the [Apache License 2.0](proofs/lean/LICENSE). The [NOTICE](proofs/lean/NOTICE) identifies the upstream commit and adaptations. [Upstream documentation](proofs/lean/UPSTREAM.md) describes the larger original project. Use the Schaper build commands above for this package.
