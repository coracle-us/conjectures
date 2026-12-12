# Classification for arbitrary centered full-spark designs

The end statement is `WBBoundary.Classification.Design.boundary` in
[WBClassification.lean](WBClassification.lean). Its conclusion is the
inspectable structure `BoundaryLaw`. A design contains a centered
nonzero column family, independent subfamilies up to size r and a
relation on every (r+1)-set. The rank-one case additionally gives a
scalar representative with no vanishing pair sum. The next package
constructs these data for every admissible order.

[Companions.lean](Companions.lean) handles partitions with no
singletons. If a selected block has at least three members, the
construction can distinguish one member and retain partners for all
others. A pair can instead be distinguished together. For rank one
the internal swap adjustment applies.

The effective count of a nonempty list is the minimum of the actual
singleton counts capped at n−1. The excess a is its positive part
above r. [MassOrder.lean](MassOrder.lean) proves upper and lower
trace bounds of order ε⁻ᵃ. The upper witness may be Werner.
[Profiles.lean](Profiles.lean) proves the exact noisy list profile
and the matching t^(1 + 1/a) bounds when a > 0, including finite
nonempty intersections. The zero-excess case has exact membership.
[InteriorLists.lean](InteriorLists.lean) gives the noiseless line
classification and an explicit common Hermitian perturbation radius
for every accepted noisy list.

These are uniform two-sided estimates. No algebraic leading
coefficient is asserted. Norms are entrywise sup norms on matrices.

## Replay

Build the ancestor packages in order. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
