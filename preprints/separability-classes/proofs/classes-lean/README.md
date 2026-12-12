# A forbidden separability label

The package formalizes the fixed-dimension obstruction and its class
conversion consequence in *Which partial separability classes exist?*
It uses Lean 4.33.1 and Mathlib at revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

## Verification

With Python 3.11 or newer and the pinned Lean dependencies available,
run `LEAN_NUM_THREADS=1 python3 -B check.py`. The checker inventories the
inputs by SHA256, builds all local modules, checks the axiom dependencies
of every installed declaration (including private and generated names),
and invokes `leanchecker` on every module. It verifies the replay
inventory and requires exactly the standard axiom union
`propext`, `Classical.choice`, `Quot.sound`. The recorded run is in
`AUDIT.log`.

## What the theorems say

All names below are in namespace `PartitionClasses`.

* `Word d` is a computational basis for the local dimensions d. A state
  is a complex matrix indexed by these words, with `Density` requiring
  positive semidefiniteness and trace one. A partition is a setoid and
  its blocks are quotient classes. Setoid inclusion is refinement.
  `BlockProduct` requires the amplitudes to factor over the blocks, with
  each factor depending only on its own coordinates. `pure` uses
  trace-one outer products of those vectors. A `Downset` is nonempty,
  and `IsLabel` means a nonempty upper set of such down-sets under
  inclusion. `profile` tests membership in the real convex hull of all
  generating projectors allowed by each down-set. The partition may
  vary from term to term.
* `Density.isLabel` uses the spectral decomposition to prove that the
  profile of every density matrix is a label. `density_of_test` proves
  that any matrix passing even one test is a density matrix.
* `rank_ensemble` obtains an affinely independent positive ensemble by
  Carathéodory's theorem. Taking the trace and then taking adjoints
  upgrades real affine independence to complex linear independence.
  Every positive-weight term kills the kernel of the mixture.
  Compressing to its range preserves independence, giving at most
  rank² terms. `product_rank_bound` proves that each minimal true
  down-set has at most rank² maximal partitions and that rank² is at
  most the squared product of the local dimensions.
* `threshold` is the down-set of partitions of 17 sites with at least
  seven blocks. `threshold_maxima` identifies its maximal elements
  using a two-block merge. `layer_antichain` treats any uniform layer.
  `seventeen_seven` and `threshold_count` prove the exact cardinality
  25,708,104,786. The proof counts colorings by kernel partitions
  and injections of their blocks, then takes a seventh finite
  difference. It requires no enumeration of billions of partitions.
* `principal_label threshold` witnesses a well-formed label.
  `dimension_gap` verifies the strict comparison to the squared
  17-qubit Hilbert dimension. `empty_class_seventeen` proves that the
  principal upper set of the threshold has empty class.
  `not_universal` refutes universal nonemptiness on this fixed space.
* `ghz_in_source` constructs a genuine GHZ projector with common
  amplitude (1+i)/2. It proves that only the largest down-set is
  true, using rank-one extremality and a blockwise splice of the
  two constant words. `labels_strict` gives strict inclusion of this
  source label into the missing target. `no_strong_conversion`
  excludes the universal conversion property for every binary
  reachability relation, hence also for LOCC. No formal model of
  LOCC is required for this empty-target argument.

The package leaves conversions restricted to nonempty targets,
realization in growing dimensions, and asymptotic dimension bounds
outside its scope.
