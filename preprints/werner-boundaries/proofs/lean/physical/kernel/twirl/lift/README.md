# From realizable moments to a common Werner state

This package sits above the analytic estimates, physical projection
formulas, moment-kernel proof and finite collective twirl. The main
namespace is `WBBoundary.Lift`.

## Main results

[WhiteBall.lean](WhiteBall.lean) certifies an explicit closed ball
of Hermitian perturbations around the maximally mixed state in the
entrywise sup norm. The finite four-phase expansion adapts the
polarization argument used for the classes project.

[Reference.lean](Reference.lean) defines the reference state as the
twirled isometric image of the uniform density on n−2 levels.
`absorbs` gives a common positive radius for perturbations in the
Hermitian Werner kernel of Y, valid for every nonempty list.
The radius uses an existential recovery bound from the parent package.
It gives all sufficiently small positive steps in the line parameter.

[Transfer.lean](Transfer.lean) states the finite-dimensional production
requirements as `Makes` and `Produces`. A realization of G gives exact
membership along the line. A realization of G + εK at trace cost
O(ε⁻ᵃ), for any fixed centered correction K, gives `rate` with the two
bounds of order t^(1 + 1/a). The argument uses Hermitian directions at
white noise to avoid demanding interior in the full complex matrix space.

[WBLift.lean](WBLift.lean) proves `all_lists`. Given the required exact
moment realizations for the allowed partitions and the centered
circuit family, the same positive definite Werner density has exactly
the desired profile for every list, with an explicit noise fraction
and a common witness having strictly negative expectation.

## Replay

Keep ancestor packages in their relative locations and check them
first. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
