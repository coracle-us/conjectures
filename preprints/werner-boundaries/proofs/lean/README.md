# Singleton boundaries in Lean 4.33.1

## What the whole proof establishes

For every n ≥ 3, d ≥ n−1 and 1 ≤ r ≤ n−2 there is a real rational
Werner state on n parties of local dimension d. For each list of
partitions, the state lies in the convex hull of the corresponding
normalized pure projectors exactly when the list contains a partition
with at most r singleton blocks. All true memberships are interior in
the trace-one Hermitian space. One rational Hermitian Werner observable
is strictly negative on the state and nonnegative on every rejected
hull. All partial transposes are positive definite. Every proper
marginal is interior to the fully separable hull.

The main existence theorem is
[`WBBoundary.Rational.main`](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/rational/WBRational.lean).
Its conclusion uses the
[`Certificate` structure](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/rational/HullCertificate.lean).
The theorem `explicit_certificate` in the same final module identifies
the state and witness with formulas at an arbitrarily small positive
rational step. This proves the main existence theorem with all its
listed properties.

## Quantitative scope

* [`WBBoundary.Attainment.all_orders`](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/WBAttainment.lean)
  gives attained minimum trace at the corrected target, the least
  admissible white fraction, and the nearest-state trace norm. For a
  nonempty list, b is the least singleton count capped at n−1.
  Put a = max(0, b−r). The minimum trace is bounded above and below
  by positive multiples of ε⁻ᵃ. If a is zero, both state optimization
  values vanish throughout a sufficiently small positive interval.
  Otherwise each has positive lower and upper bounds proportional to
  t^(1 + 1/a). The latter statements extend to finite nonempty
  intersections using the largest a. The metric convention uses the
  full trace norm, the real trace of the matrix absolute value.
* [`WBBoundary.Intervals.all_rules`](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/rational/intervals/WBIntervals.lean)
  gives one rational line point and strictly ordered open intervals
  of white fractions, covering each successive rule j from r through
  n−2, followed by full separability. There are rational choices in
  each interval. Taking r = 1 starts with the first rule.
* [`WBBoundary.Physical.robust`](physical/PhysicalWitness.lean)
  bounds errors in three linear readings that preserve strict
  exclusion. The formulas use the explicit quadratic witness
  constant and white fraction. The higher-power estimates and
  positive approximation costs are both checked.

The proof uses existence of a sufficiently small positive step. It
does not verify the paper's particular step, its numerical bound T
on the production cost or the Frobenius estimate for inversion.
The two-sided power bounds do not include a limit for the scaled
minima, a leading coefficient or its algebraicity. The Section 8
classification of the full conic image, its extensions to lists
and intersections, and separate combinatorial corollaries on block
counts and depth are outside this formalization.

## Proof layers

Each row links to its own guide. A child uses the pinned projects
above it. All local prerequisites are included in this tree.

| Layer | Purpose |
| --- | --- |
| [Root](WBBoundary.lean) | General analytic estimates on generated cones |
| [Physical](physical/README.md) | Tensor operators, signed moments, witness and controlled errors |
| [Kernel](physical/kernel/README.md) | Exact kernel by assignment costs and a bounded representative |
| [Twirl](physical/kernel/twirl/README.md) | Collective invariance, finite averages and embedding |
| [Lift](physical/kernel/twirl/lift/README.md) | White interior and absorption of the kernel |
| [Production](physical/kernel/twirl/lift/production/README.md) | Explicit tensor realizations with bounds |
| [Projection](physical/kernel/twirl/lift/production/projection/README.md) | Full Gram realizations and controlled correction cost |
| [Classification](physical/kernel/twirl/lift/production/projection/classification/README.md) | All partition lists for arbitrary admissible designs |
| [Designs](physical/kernel/twirl/lift/production/projection/classification/designs/README.md) | Concrete integer columns and circuits for all n,d,r |
| [Attainment](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/README.md) | Compactness and the three minima |
| [Marginals](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/README.md) | Every proper subsystem and every partial transpose |
| [Rationality](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/rational/README.md) | Main theorem on trace-one convex hulls |
| [Intervals](physical/kernel/twirl/lift/production/projection/classification/designs/attainment/marginals/rational/intervals/README.md) | All successive rules on a single line |

## Replay

The thirteen local projects contain 131 Lean modules and 1,883
declarations, including 1,462 theorem constants. The totals count
private declarations and compiler-generated names. They include the
eight dispersion modules copied into the physical layer.

Use Python 3.11 or later, Lean 4.33.1 and a prepared Mathlib package
cache including compiled dependencies. The manifests pin Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, give
the absolute package cache path or make an existing cache available
at `.lake/packages` and run the second command.

```sh
export PACKAGES=/absolute/path/to/.lake/packages
sh verify.sh
```

[verify.sh](verify.sh) checks all thirteen layers in dependency order.
It creates relative links for the nested package caches and preserves
the supplied logs. Each layer's `check.py` verifies the inventory and
pins, builds all its modules, checks the axioms of every declaration
including generated and private ones, and replays every local module
through Lean's `leanchecker`. It verifies that the source hashes
remain unchanged. The exact axiom union is `propext`,
`Classical.choice`, and `Quot.sound`. The single command
`python3 -B check.py` at this top level covers only the first layer.

For a fast integrity check of the recorded runs, use
`python3 -B inventory.py`. This compares all recorded input digests
with the current sources and checks the declaration and replay lists
in the thirteen `AUDIT.log` files. It does not run Lean.

## Root package

The root package proves the analytic estimates in Sections 6 and 7.
Its statements use arbitrary finite site sets, complex normed spaces for
the local vectors and their outputs, and real linear measurements of the
ambient state space. The proofs apply in every finite dimension.

## Analytic estimates

* [ExteriorData.lean](ExteriorData.lean) defines the hypotheses on the
  circuits and on a pure tensor's alternating outputs. A circuit on
  r+1 sites has coefficients with absolute values between 1 and C.
  The signal is the sum of the squared output norms. The defect sums
  the squared norm of the total output and the squared norms of the
  circuit combinations. The inputs at singleton sites have unit norm.
* [ColumnOps.lean](ColumnOps.lean) and
  [CircuitCuts.lean](CircuitCuts.lean) prove the needed bounds with
  elementary column operations. A contraction onto the first factor
  produces a linear combination of input columns with small norm.
  Adding combinations of other singleton columns does not change an
  alternating output. Applying the norm bound after the column changes
  gives the product of the improved factors. This proof includes the
  singular cases without a choice of wedge normalization.
* [QuadraticEstimate.lean](QuadraticEstimate.lean) and
  [PowerEstimate.lean](PowerEstimate.lean) prove the pure-term bounds,
  including the constants B and D of the paper. For k=r+a<n singleton
  sites, the exponent of the signal is a+1 and the exponent of the
  defect is a. [PowerAddition.lean](PowerAddition.lean) proves closure
  under addition using a polynomial form of Young's inequality.
* [PowerCones.lean](PowerCones.lean) gives
  `Readings.Generated.quadratic` and `Readings.Generated.power` on
  the entire conic hull. Each generator can use a different singleton
  set. [WhiteBounds.lean](WhiteBounds.lean) supplies the uniform
  Kmax bound. [Witness.lean](Witness.lean) gives the observable,
  exact noise fraction and a one-sided error budget on mass, signal
  and defect for strict exclusion of approximate data.
* [RateLower.lean](RateLower.lean) gives a mass lower bound, plus
  explicit lower bounds on admissible white noise and distance in any
  finite-dimensional norm. For positive a, the exponent is 1+1/a.
* [RateUpper.lean](RateUpper.lean) introduces the assumptions needed
  to match those rates. `Absorbs` is a relative ball about the background
  in a specified subspace. `Approximation` asks for cone elements
  agreeing with the corrected direction modulo this subspace and
  having norm at most M divided by ε to the power a. The proof absorbs
  the difference and uses interior at white noise to cancel the
  correction. [WBBoundary.lean](WBBoundary.lean) combines the bounds
  in `generated_sharp`. [Simultaneous.lean](Simultaneous.lean) proves
  the exact zero case under an exact representative assumption and
  combines finitely many tests using the largest excess count.
  `Bounds.distance` produces a nearby normalized member of the cone.

All names are in `WBBoundary`. The two-sided results give positive upper
and lower constants for the powers. The leading coefficient and its
algebraicity require a further argument. The root proof keeps production
of the approximating operators and the background absorption property
as explicit hypotheses. The nested physical packages prove both for the construction above.

