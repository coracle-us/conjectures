# The stable divisor of signed edge colorings and its first width

[Manuscript](../manuscript.pdf) · [Blind review](review/Read-first.md) · [Mathematical statement](review/Original.md) · [Formal statement](review/StableContent.lean)

Fix degree \(r\ge2\). Over all width-\(m\) bipartite multigraphs with labeled edges the **first** width with the eventual integer gcd is \(r-1+v_2((r-1)!)\). For each prime \(p\), write \(f_p(i)=v_p(i!)\). The limiting valuation on the unnormalized signed sum is
\[
 U_p(r)=\sum_{i=0}^{r-1}\left[f_p(i+\lfloor i/(p-1)\rfloor)-f_p(i)\right].
\]
Subtract \(f_p(r)\) for the normalized signed count. For \(p=2\) the unnormalized limit is \(\binom r2\). The integral Specht Gram content for shape \((m^r)\) uses the unnormalized value.

[Ercan, Theorem 13](https://arxiv.org/pdf/2612.11136v1#page=14) supplies the comparison with connected simple graphs at \(m>(r-1)^2\). In that entire range the exact normalized limit applies. The early threshold in this draft is for the multigraph gcd. The square all-ones table is one entry of the family. This result alone cannot decide its nonvanishing.

## Scope and prior work

The graph and Specht interpretations use [Ercan](https://arxiv.org/pdf/2612.11136v1#page=19) and [Jolliffe and Martin](https://doi.org/10.1093/qmath/haab023). Ercan established stabilization, common prime squares and several low-degree cases. [Juenemann, Lemma 2.3 and Theorem 2.4](https://hexagonmath.org/pdf/2611.01511v1#page=5) give the factorial minimum and an iterative lower bound. [Caracciolo, Sokal and Sportiello](https://arxiv.org/pdf/1105.6270#page=4) give the classical minor identity. Compare the triangularity in [Bowman, Doty and Martin](https://arxiv.org/pdf/2206.12001#page=8) and the prime-characteristic permanent property in [Glynn](https://doi.org/10.1007/s10623-011-9501-5).

Our proposed contributions are the weighted integral test for a permanent, its use in a finite recurrence, the deficit estimate with a linear stabilization time, and the matching obstruction from a modified chain of minors. The earlier chain and boundary arguments are included here. No geometric vanishing theorem is needed. Priority and the mathematical interpretations warrant independent review.

## Reproduce the formal result

From a fresh extraction, with Git and elan installed and access to the locked dependencies, run

```sh
cmp review/StableContent.lean lean/StableContent.lean
cd lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build Rect
lake env lean Check.lean
lake env leanchecker -v --fresh Rect
```

The exact [independent statement](review/StableContent.lean) imports Mathlib alone. Its definitions are used by [Rect.stability](lean/Rect/StableReview.lean). Sharpness means there exists a balanced table failing the next prime power. First width is expressed as a primewise equivalence. See the [statement and axiom output](evidence/axioms.log) and [clean build](evidence/build.log). With Lean 4.34.0, Mathlib v4.34.0, cached dependencies and a fresh project build, Lake completed 8,964 jobs. All 45 printed axiom checks report exactly `propext`, `Classical.choice` and `Quot.sound`. The [fresh kernel replay](evidence/replay.log) completed in 16 minutes and 24 seconds with exit code zero. The formal sources contain no proof placeholders and no native decision procedures. See [NOTICE](lean/NOTICE) for attribution of the eight upstream modules and the adapted arguments.

Key proof files in `lean/Rect/` are `Straighten.lean` for the integer permutation lemma, `Routes.lean` for the labeled contraction, `MinorTest.lean` and `Relabel.lean` for arbitrary alternating tests, `Permanent.lean` for the finite recurrence, `Eventual.lean` for the stable chain, `Penalty.lean` for the linear bound, and `Delay.lean` and `CommonTime.lean` for the first width.

## Independent computations

Use Python 3.10 or later with assertions enabled from this proofs directory.

```sh
python3 -B experiments/recur.py
python3 -B experiments/fifteen.py
```

The [first transcript](evidence/recur.txt) checks both formulas for the limit, the threshold obstruction, and the finite lower bound against the recurrence on 39,784 triples. It compares the recurrence with integer chain witnesses through degree 15. The [second transcript](evidence/fifteen.txt) uses the four additional arguments on pages 9 and 10. It enumerates the sorted boundary arms and checks the costs and dynamic programs on 2,250 triples. This last finite assertion depends on the mathematical reductions on those pages. It has no Lean proof in this package. There is no numerical input to `Rect.stability`.

The [standalone manuscript](../paper/main.tex) can be rebuilt using Tectonic or two passes of pdfLaTeX. The transcript checks in [audit.py](experiments/audit.py) do not rerun Lean.
