# Multiplication of Schmidt number by a PPT state

This Lean package proves the exact-output criterion, the universal multiplier and tensor test, the optimal success probability, and the activation thresholds in the [paper](../../../paper/main.tex). The research manuscript before the editorial changes to its byline, verification notes and code path had SHA256 `ae25e2abb8871d2586aa2056cd12411d768bfb05a747e53f1de6cfeeb39f4371`. It imports the frozen [rectangular](../wb_rect_kernel/README.md) and [Schmidt](../wb_rect_kernel/schmidt/README.md) packages through a directed path dependency.

## Precise statements

Import `Multiplier`. All listed names are in that namespace.

[Rank](Multiplier/Rank.lean) and [Cone](Multiplier/Cone.lean) use arbitrary finite index types for the two parties. A ket is a rectangular complex matrix. Its Schmidt rank is its complex matrix rank. `Bound r X` is equivalent to a finite ensemble of rank-at-most-r kets, with weights absorbed into the vectors. `exact_number` proves that every positive semidefinite operator admits a minimizing ensemble. `State` requires positivity and trace one. `pt` transposes the second party, and `PPT` includes both state conditions. [Tensor](Multiplier/Tensor.lean) orders factors by party via an explicit permutation of the Kronecker product. `BP r W` tests the real part of the trace pairing with every ket projector of rank at most r. This definition applies to every complex matrix, including the Hermitian operators of the paper.

Write \(b=as\) with \(a,s\ge2\), and let \(0<p\le (ab+b-a)^{-1}\). [Resource](Multiplier/Resource.lean) uses the actual matrix
\[
 \tau=(1-p)Q_a\otimes Q_b+pP_a\otimes P_b,\qquad
 P_j=\operatorname{vec}(I_j)\operatorname{vec}(I_j)^*/j,\qquad Q_j=(I-P_j)/(j^2-1).
\]
Each party has local dimension \(ab\). [Powers](Multiplier/Powers.lean) defines `copies X Y n` by appending n identical copies of Y to X, keeping Alice's factors together.

- [multiplier_and_test](Multiplier/Powers.lean) proves PPT, \(\mathrm{SN}(\tau)=s\), \(\mathrm{SN}(\tau^\Gamma)=2\), state preservation, and for every partner state and every natural n
  \[\mathrm{SN}(X\otimes\tau^{\otimes n})=s^n\mathrm{SN}(X),\qquad W\otimes\tau^{\otimes n}\in\mathrm{BP}_l\ \Longleftrightarrow\ W\in\mathrm{BP}_{ls^n}\quad(a\mid l).\]
  `universal_multiplier` only assumes that X is positive semidefinite. `tensor_test` has no partner-state hypothesis.
- [auxiliary_posDef and separable_limit](Multiplier/Interior.lean) prove strict positive definiteness of the transpose below the endpoint and convergence of both operators to separable endpoints as p tends to zero from above.
- [exact_output_criterion](Multiplier/Criterion.lean) proves the general implications for any resource of Schmidt number at most s when a single product filter sends \(P_a\otimes Y\) to a positive multiple of \(P_{as}\). [Seed](Multiplier/Seed.lean) proves equivalence of this exact product-filter condition to the unseeded bounded-width condition. The premise permits arbitrary unnormalized local filters. The proof of the two-way tensor test uses [probe contraction and lifting](Multiplier/Probe.lean) and the [Bell-factor support argument](Multiplier/Bell.lean).
- [optimal_success](Multiplier/Success.lean) proves the maximum weight of \(P_{ls^n}\) obtainable exactly from \(P_l\otimes\tau^{\otimes n}\) is \(p^n\), simultaneously for the three operation classes described below. Here \(l>0\), \(a\mid l\), and n may be zero.
- [activation, universal_auxiliary and optimal_costs](Multiplier/Activation.lean) use the rank-two negative-probe definition of one-copy distillability. A negative probe of rank at most \(2s\) on the transpose is equivalent both to assistance by some PPT state of transposed Schmidt number at most s and to assistance by a single state chosen before the partner dimensions and input. A product auxiliary covers s equal to one. For first negative rank \(h>2\), the simultaneous minimum costs are \((2,\lceil h/2\rceil)\).

## Success and scope

[Operations](Multiplier/Operations.lean) defines `OneWay` by a finite complete Alice measurement and a Bob success coisometry conditioned on its outcome. `bob_complement` verifies the failure branch. The [protocol](Multiplier/Protocol.lean) realizes this using [signed cyclic shifts](Multiplier/Signs.lean) and [explicit local matrices](Multiplier/Measurement.lean). [Composition](Multiplier/Compose.lean) and [basis changes](Multiplier/Labels.lean) allow a single a-dimensional seed factor to be reused successively from the growing pure output.

`Separable` allows arbitrary finite sums of product Kraus conjugations with a trace bound on positive inputs. `coneWeights` allows all real-linear maps with that trace bound preserving all Schmidt bounds. Every one-way protocol used here is separable, and every separable operation satisfies the latter conditions. The [general upper bound](Multiplier/Upper.lean) holds for the largest class. It keeps the remaining copies mixed when ruling out a separable contribution, then uses positivity to discard every pattern containing that contribution. The lower bound is attained by a finite one-way LOCC protocol. Consequently the same optimum holds for any intermediate class. A general syntax and semantics for arbitrary LOCC protocols are outside the package.

Further questions outside the formalization include the general closure converse for filter sequences, the approximate-target success bound and other claims about rank-deficient resources.

## Replay

Use Lean 4.33.1, Python 3.9 or later, and the frozen dependency cache with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Keep both upstream directories and their original audit logs in place. From this folder run

```sh
mkdir -p .lake
if [ ! -e .lake/packages ]; then
  ln -s ../../wb_rect_kernel/.lake/packages .lake/packages
fi
python3 -B check.py
python3 -B check.py --fresh-source --axioms-only
```

[check.py](check.py) verifies the two dependency inventories, package revisions, tracked dependency cleanliness, Lean sources and module coverage. It prints 37 definitions and 30 principal statements, checks all 173 named theorem dependencies, and inspects every local constant including generated declarations. The exact axiom union is `propext`, `Classical.choice` and `Quot.sound`.

[AUDIT.log](AUDIT.log) records successful kernel replay of all 22 modules, with 310 local constants including 236 theorem constants. [CLEAN.log](CLEAN.log) records a fresh build from copies of all three packages without their local build caches. The 26 input hashes, statement reports and axiom reports agree. Both runs reused the pinned external dependency cache.
