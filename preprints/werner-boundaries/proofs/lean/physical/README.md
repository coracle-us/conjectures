# Tensor operators, signed moments and a common witness

This package connects the analytic estimates in the parent directory to
ordinary finite complex matrices. Its namespace is `WBBoundary.Physical`.
Site and label sets are arbitrary finite types. The tensor space has
basis indexed by all words from sites to labels. A pure generator in
[PhysicalCones.lean](PhysicalCones.lean) is an unnormalized projector on a
vector factoring over the blocks of some partition in a given list. The
cone `tested` is their conic hull.

## Main results

* [SignedGram.lean](SignedGram.lean) proves the Gram identity for signed
  permutation moments. Each output is a signed sum of permutation actions
  with one specified slot, divided by the square root of (n−1)!.
  [Average.lean](Average.lean) proves the total energy bound with n!.
* [TensorSlice.lean](TensorSlice.lean) constructs the contractive adjoint
  at one tensor factor. [SingletonProducts.lean](SingletonProducts.lean)
  handles arbitrary residual tensors. [Alternation.lean](Alternation.lean)
  proves invariance under column additions. Together with
  [BlockFactor.lean](BlockFactor.lean) these discharge the pure-output
  assumptions of the analytic estimates on the whole list cone.
* `quadratic` and `power` in [PhysicalCones.lean](PhysicalCones.lean)
  hold uniformly over the list when each partition has enough
  singletons. `Y_positive` and `positive_bounds` apply to all positive
  semidefinite operators.
* [MomentOperators.lean](MomentOperators.lean) builds an actual
  Hermitian Werner matrix for the witness and verifies its trace
  pairing. [PhysicalWitness.lean](PhysicalWitness.lean) proves the
  white-noise and perturbation bounds. [BoundarySection.lean](BoundarySection.lean)
  extends the inverse formula to local dimension n−1.
* [WBExterior.lean](WBExterior.lean) proves `common_witness` for a
  trace-one background with zero signed moments, a centered target
  family with positive signal satisfying the circuits, and any positive
  step. Every list with at least r+1 singleton sites in every partition
  fails after the stated white admixture. The theorem establishes
  trace one and witness exclusion. Physical positivity of the selected
  point on the line needs the separate small-step construction.
* [CenterCorrection.lean](CenterCorrection.lean) verifies the projector
  onto the zero-sum subspace and positivity of its circuit coefficient.
  [PowerConsequences.lean](PowerConsequences.lean) gives the mass,
  noise and distance lower bounds. The matrix distance here uses
  Mathlib's elementwise norm. The analytic theorem in the parent
  package works for any finite-dimensional norm.

Eight local modules are verbatim copies of the dispersion proof.
`DispForms` provides centered matrices, and `PermConditional`,
`PermSection`, `PermTensor`, `PermSigns`, `PermWords`, `PermScalar`
and `PermWerner` provide the tensor convention, signed counting
and inverse ingredients. They are included in this package's replay.
The signed statistic `Y` uses the incidence matrix itself. The previous
dispersion statistic `Z` subtracts the identity from the incidence
matrix.

## Replay

Build the parent as described in its README. In this directory use

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```

The checker hashes the parent inputs too. The local kernel replay covers
all 24 modules, including the eight reused ones.
