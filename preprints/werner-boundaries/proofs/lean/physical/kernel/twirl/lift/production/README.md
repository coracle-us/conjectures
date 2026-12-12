# Explicit product tensors for prescribed exterior amplitudes

This package proves the construction for projected columns in §4
and the uniform numerator bound needed for §7. It uses arbitrary
finite site types. The namespace is `WBBoundary.Production`.

## Main results

* [GramIdentity.lean](GramIdentity.lean) and
  [Cofactors.lean](Cofactors.lean) compute the Gram readings in
  local dimension n−1. The amplitudes are alternating sums on a
  chosen labeling of the complement of one site. On simple tensors
  they are exactly the signed maximal minors times the local inputs.
* [Assignments.lean](Assignments.lean) constructs one product of
  block vectors. A block can keep its auxiliary Vandermonde rows
  or insert the prescribed value at a site j and the spare basis
  direction at a partner in its block. The set S contains the
  distinguished singletons. A partner map is required only on its
  complement. [OneChange.lean](OneChange.lean) proves that exactly
  one term contributes at each site outside S. The singleton outputs
  then follow from linear independence and the zero total.
* [ProductionCost.lean](ProductionCost.lean) proves `prescribed` and
  `gram_production`. If the singleton input rows form an invertible
  matrix P, each singleton output is proportional to its input and
  the target columns sum to zero, the prescribed Gram matrix is
  attained. Trace times |det P|² is bounded by a fixed capacity
  depending on the partition, choice of labels, partner map and norm
  bound of the data. Capacity is independent of P within those bounds.
* [Discrete.lean](Discrete.lean) gives the fully product analogue
  for a centered family independent away from one site.
  [WBProduction.lean](WBProduction.lean) handles the rank-one case
  with an internal pair whose scalar sum is nonzero.

The quantitative bound suffices for the asymptotic estimates. It
uses fixed cofactors and finite products, with no claim of the
specific numerical step in the manuscript.

## Replay

Build the ancestor packages in order. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
