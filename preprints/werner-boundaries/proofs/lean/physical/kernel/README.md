# A combinatorial kernel proof for signed permutation readings

The package works with arbitrary finite site and label types.
It uses the concrete permutation operators and the signed moment
matrix `Y` from its parent. The main namespace is `WBBoundary.Kernel`.

For n sites, `kernel_iff` says that Y vanishes precisely when all
permutation readings can be realized on n−2 levels. The statement
uses n≥2 and includes any ambient dimension. The theorem
`hermitian_iff` preserves Hermiticity. The analogous `anti_iff` and
`anti_hermitian_iff` handle the alternating scalar and n−1 levels.
[BoundedLift.lean](BoundedLift.lean) obtains a common bounded
real-linear choice of Hermitian representative. Its bound is
existential and suffices for a small-step argument.

## Proof

[LowZero.lean](LowZero.lean) uses a repeated letter to cancel
permutation signs in every matrix entry. For the reverse inclusion,
a linear functional annihilating the low-dimensional readings vanishes
on the incidence functions of words. Write its coefficient on a
permutation σ as f(σ), and put g(σ) equal to the sign times f(σ).

[TwinWords.lean](TwinWords.lean) constructs colorings with two repeated
letters. For two pairs the stabilizer sum has four terms. For a triple
it has six. [DifferenceLaws.lean](DifferenceLaws.lean) converts those
sums into identities for first differences of g. Fix an anchor b and
compare g before and after swapping j with b. Swapping two other sites
leaves the difference unchanged. It therefore depends only on σ(j)
and σ(b). The triple identity writes the difference as a potential
at σ(j) minus that same potential at σ(b).

[Assignment.lean](Assignment.lean) concludes that g is a constant
plus a sum of assignment costs A(i,σ(i)). Indeed subtracting that sum
makes every swap with the anchor preserve the function. It is then
constant. Consequently the original functional annihilates every
reading vector with Y zero. [MomentRange.lean](MomentRange.lean)
uses finite-dimensional duality to obtain a low-level representative.
The proof uses no symmetric-group character table or dimension formula.

## Replay

Build the parent packages first and preserve their relative locations.
Then run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
