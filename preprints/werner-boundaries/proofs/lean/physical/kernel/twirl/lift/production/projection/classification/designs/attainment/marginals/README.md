# Proper marginals and partial transposes

[WBMarginals.lean](WBMarginals.lean) proves
`WBBoundary.Marginals.all_sites`, which adds two statements to the
parent attainment theorem throughout one sufficiently small interval
of positive parameters.

* Every proper marginal is trace one, invariant and in each nonempty
  list cone. After the prescribed admixture of white noise the
  marginal is positive definite. It stays in every such cone under
  arbitrary Hermitian perturbations up to the stated positive radius.
* Every partial transpose is positive semidefinite and becomes
  positive definite after the same admixture.

[PartialTrace.lean](PartialTrace.lean) and
[TraceActions.lean](TraceActions.lean) define the marginal directly on
the tensor word basis and prove the formulas for its trace, permutation
readings, and collective rotations. [DistinctWords.lean](DistinctWords.lean)
interpolates arbitrary readings when at least as many levels as retained
sites are available. [MarginalSign.lean](MarginalSign.lean) treats a
single omitted site by identifying the alternating reading with the
corresponding diagonal moment. Subtraction of the appropriately
weighted twirled product restores the smaller-dimensional span.
[ProperMarginals.lean](ProperMarginals.lean) absorbs the resulting
perturbations into the reference state. [Cuts.lean](Cuts.lean)
uses the word-basis partial transpose, proving positivity on each
bipartition cone by conjugating just its selected block factors.

## Replay

Build the ancestors first. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
