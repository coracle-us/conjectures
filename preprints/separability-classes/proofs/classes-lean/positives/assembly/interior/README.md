# Interior of every nonempty class

This package proves the full open-ball and rational-center statement
in *Which partial separability classes exist?* It works in the original
matrix model of the parent projects. The norm used for a matrix is the
maximum modulus of its entries.

## Results

In `WBInterior.lean`, `PartitionClasses.Labels.interior_theorem` assumes a
single state with profile U in positive local dimensions. It produces a
positive definite center with rational real and imaginary coordinates and
a radius ε > 0. Every trace-one Hermitian matrix less than ε from the
center is positive definite and has profile exactly U.
`dimension_and_interior` combines this with the dimension condition for
realizing a prescribed label.

* `FourierPair`, `FourierTensor`, `FourierExpansion` and `FourierBall`
  use product vectors whose local amplitudes are eₐ + z eᵦ, with z
  a fourth root of unity. The phase-weighted sum of projectors extracts
  each matrix unit, and the unweighted sum gives a positive multiple
  of I. Taking the real parts of the coefficients for a Hermitian
  perturbation proves that I + B belongs to every product cone when
  the maximum modulus of any entry of B is at most
  4ⁿ / ∏ᵢ(8dᵢ) = 1/(2ⁿD).
* `BoundedProducts` and `CompactProducts` bound block factors using a
  largest-modulus word, then prove compactness of the trace-one
  generating families. `CompactTests` bounds the length of each
  ensemble by the earlier rank-squared theorem. A finite union of
  compact images then proves compactness of each convex hull.
* `ConeSlack` and `OpenClass` combine the identity ball with the open
  complement of the false tests. Every sufficiently small positive
  white admixture gives an interior state of unchanged profile.
* `RationalEntries` and `TraceCorrection` approximate by Gaussian rational
  matrices and apply a continuous affine retraction onto the trace-one
  Hermitian space. It preserves rational real and imaginary entries.

## Replay

Keep the directory hierarchy under `positives/assembly`. With Python
3.11 or later, Lean 4.33.1 and the pinned Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
LEAN_NUM_THREADS=1 python3 -B check.py
```

The checker hashes all prerequisite and local source inputs, builds all
12 modules, inspects the axiom dependencies of all 136 local declarations
including 107 theorem declarations, and runs `leanchecker` on every module.
The audit log reports the exact union `propext`, `Classical.choice`,
`Quot.sound`. Each earlier package has its own checker and log.
