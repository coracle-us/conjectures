# Concrete integer designs and the all-n theorem

The headline result is `WBBoundary.Explicit.all_n` in
[WBDesigns.lean](WBDesigns.lean). It takes natural numbers n, d, r
with 1 ≤ r, r + 1 < n and n − 1 ≤ d. It gives the full
`BoundaryLaw` of the parent classification package for the stated
columns and the twirled uniform density on the first n−2 local
levels. There are no extra realizability or circuit hypotheses.

For r = 1 the scalar entries are 1 except for 1−n at the last site.
For r ≥ 2 they are the signed binomial weights times consecutive
powers of the one-based node indices. The proof allows arbitrary
site types with an explicit enumeration and specializes to the
identity enumeration on `Fin n`.

* [Nodes.lean](Nodes.lean) derives the signed binomial factor by
  multiplying the differences from each node.
* [Cancellations.lean](Cancellations.lean) uses the leading
  coefficient identity in Lagrange interpolation, on both the full
  set and all circuit sets.
* [LongFamily.lean](LongFamily.lean) proves independence with
  Vandermonde minors. [ShortFamily.lean](ShortFamily.lean) gives
  the rank-one two-point relations and the nonvanishing pair sums.
* [Orders.lean](Orders.lean) assembles the integer columns, integer
  coefficients and the finite maximum bound C.

The accepted profiles and the two-sided estimates hold throughout a
sufficiently small positive interval of line parameters. The interval
is existential. The package makes no numerical claim about its
endpoint.

## Replay

Build the ancestor packages in order. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
