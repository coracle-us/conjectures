# A single state and successive open intervals

[WBIntervals.lean](WBIntervals.lean) proves
`WBBoundary.Intervals.all_rules`. Fix n, d, r with
1 ≤ r, r + 1 < n and n − 1 ≤ d. The theorem gives an arbitrarily
small positive rational step t. It provides the main rational
state-and-witness certificate from the parent package and also
treats a variable white fraction z on the same line.

For each j from r through n−1 let k = j−r and
g = t^(1 + 1/(k+1/2)). The interval (g,2g) lies strictly inside
(0,1). These intervals are strictly ordered and disjoint. In every
such interval the state is Werner invariant, has trace one, and
is positive definite along with every partial transpose. Its
proper marginals are interior to every nonempty list test.
For j < n−1, membership in a nonempty list hull is equivalent to
the presence of a partition with at most j singleton sites. For
j = n−1 every nonempty list holds. All these true memberships are
interior. The theorem `Successive.rational` supplies a rational
white fraction and a rational state in each interval.

[PowersBetween.lean](PowersBetween.lean) places the interval strictly
between the threshold orders. [ThresholdBands.lean](ThresholdBands.lean)
uses a further positive admixture of white noise to get an interior
ball from a strictly lower admissible white fraction.
[SimultaneousBands.lean](SimultaneousBands.lean) takes one common
range of t for the finitely many lists and checks the truncation of
the effective count at n−1. These intervals need not exhaust all
white fractions. No equality between thresholds of different lists
with the same count is needed.

## Replay

Build the ancestors first. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
