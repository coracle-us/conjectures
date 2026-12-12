# Recovering a Werner operator by embedding and twirling

This package proves Schur–Weyl duality for arbitrary finite site and
letter types in universe zero, constructs a finite convex twirl, and
applies the reading-kernel result in the parent package. The main
namespace is `WBBoundary.Collective`.

## Main results

* [Schur.lean](Schur.lean) identifies the unitary commutant with the
  permutation span, even when the local dimension is below the
  number of sites. The algebraic proof uses a finite bicommutant
  argument, word orbits, finite interpolation and continuation.
* [Twirl.lean](Twirl.lean) shows that invariant operators are determined
  by their permutation readings. The twirl belongs to the convex hull
  of the collective-unitary orbit, preserves all permutation readings
  and is linear. Existence follows by minimizing the squared Frobenius
  norm on the compact convex hull.
* [LocalActions.lean](LocalActions.lean) proves that rectangular local
  changes and the twirl preserve each list cone.
  [Embed.lean](Embed.lean) proves the identities for an isometric
  inclusion followed by the twirl.
* [WBCollective.lean](WBCollective.lean) proves the exact preimage
  tests `low_iff` for n−2 levels and `marginal_iff` for n−1 levels.
  For Hermitian Werner operators with Y zero, `bounded_recovery`
  gives one positive constant bounding a Hermitian preimage norm by
  the target norm times that constant. Norms use the entrywise
  supremum convention.

The duality and minimum arguments generalize the local
`wb-spin-separability/lean/Central*` proofs. All source needed for
replay is included here or in the ancestor packages.

## Replay

Build the parent packages first and keep the directory structure.
With their local dependency cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
