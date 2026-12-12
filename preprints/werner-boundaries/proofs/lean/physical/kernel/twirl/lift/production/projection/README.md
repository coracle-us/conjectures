# Projection and uniform upper mass estimates

This package turns the product construction into exact Gram
realizations and proves the upper cost for G + ε P₀. The namespace
is `WBBoundary.Projection`.

## Proof

[Coordinates.lean](Coordinates.lean) obtains an isometric frame on
the distinguished singleton span. [Residual.lean](Residual.lean)
projects the columns onto this span and splits the orthogonal
residual into one-coordinate families. Each residual vanishes on
the singleton sites. Its synthesis uses fresh orthonormal inputs
and therefore bounded cost.

[Augmented.lean](Augmented.lean) realizes G + ε P₀ with columns
(wᵢ, √ε (eᵢ − 𝟙/n)). For a distinguished set S of k sites, choose
an independent r-subset T of S and an anchor outside S. Take dual
functionals for T on the first component and differences between the
remaining singleton coordinates and the anchor on the second.
[Triangular.lean](Triangular.lean) proves the resulting measurement
matrix has determinant (√ε)^(k−r). [Extraction.lean](Extraction.lean)
factors this determinant through the projected singleton matrix.
The determinant of the restriction to any isometric frame has a
common bound from the operator norms of the measurements. This
gives the required lower bound for the singleton volume.

## Main results

* `partition_exact` takes a nonempty set of independent singletons
  and a partner for every remaining site. It realizes the full
  centered Gram family.
* `partition_upper` gives the trace estimate O(ε⁻⁽ᵏ⁻ʳ⁾) for k
  distinguished sites with at least two remaining sites.
* `discrete_upper` gives O(ε⁻⁽ⁿ⁻¹⁻ʳ⁾) for fully product inputs.
* `from_exact` adds the correction at bounded mass to any exact
  realization.

All upper bounds are uniform over 0 < ε ≤ 1. The target dimension
can be any d ≥ n−1.

## Replay

Build the ancestor packages in order. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
