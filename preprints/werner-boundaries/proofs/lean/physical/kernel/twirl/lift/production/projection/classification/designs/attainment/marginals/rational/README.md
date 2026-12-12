# Real rational states and one observable

[WBRational.lean](WBRational.lean) proves `WBBoundary.Rational.main`.
Its parameters are natural numbers n, d, r satisfying 1 ≤ r, r + 1 < n,
and n − 1 ≤ d. The only conclusion is the existence of a state and
witness satisfying the inspectable `Certificate` structure in
[HullCertificate.lean](HullCertificate.lean).

The state and the witness have real rational entries and are Werner
invariant. The state has trace one and is positive definite. It lies
in the convex hull of unit projectors for each list exactly when some
partition on the list has at most r singleton blocks. The witness is
Hermitian, strictly negative on the state and nonnegative on each
rejected hull. The certificate includes positive definiteness of
every partial transpose and an interior ball in the trace-one
Hermitian space for each accepted hull. Every proper marginal has
an interior ball in each nonempty list hull, including the fully
separable hull. Empty retained subsystems are covered.

`explicit_certificate` gives the actual formulas and a positive
rational step smaller than any specified positive real bound. Its proof
does not verify the particular step in the paper.

[RationalReadings.lean](RationalReadings.lean) obtains rational
entries from rational permutation readings without an independence
assumption. A rational-linear projection onto the rational scalars
preserves the complex span of the zero-one permutation matrices and
fixes those readings. Uniqueness in the invariant space proves the
claim. [RationalMatrix.lean](RationalMatrix.lean),
[RationalScalars.lean](RationalScalars.lean) and
[RationalWitness.lean](RationalWitness.lean) check the arithmetic of
the reference, signal, white fraction and separator.

## Replay

Build the ancestors first. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
