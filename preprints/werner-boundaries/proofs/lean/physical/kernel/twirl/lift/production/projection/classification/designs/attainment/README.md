# Attainment and trace distance

[WBAttainment.lean](WBAttainment.lean) proves
`WBBoundary.Attainment.all_orders` for every design from the parent
package. It includes the whole boundary law and adds the following.

* For each nonempty list and every correction parameter in (0,1],
  a Werner operator realizes the corrected Gram matrix and minimizes
  trace over the entire tested cone. Its trace obeys the two-sided
  power bounds.
* The optimal white-noise fraction and the minimum trace-norm
  distance to a normalized state in the tested cone are both
  attained. They vanish on accepted lists and have the indicated
  two-sided power bounds on the remaining lists. The same holds for
  every nonempty finite intersection, with the largest excess.

[ClosedProducts.lean](ClosedProducts.lean) uses coordinate patch
identities to prove closedness of the block-product condition.
[TraceHull.lean](TraceHull.lean) and
[MinimumMass.lean](MinimumMass.lean) establish compactness and
minimization. [TraceMetric.lean](TraceMetric.lean) defines the norm
by the real trace of the matrix absolute value via continuous
functional calculus. [MetricComparison.lean](MetricComparison.lean)
bounds it against the maximum absolute entry. The convention here
uses the full trace norm without a factor of 1/2. The witnesses and
the achieved minima are linked in
[Threshold.lean](Threshold.lean) and
[OrdersAttained.lean](OrdersAttained.lean).

The estimates give two-sided constants. They do not assert an
algebraic leading coefficient or a Puiseux expansion.

## Replay

Build the ancestors first. With their cache available, run

```sh
mkdir -p .lake
ln -s ../../.lake/packages .lake/packages
LEAN_NUM_THREADS=1 python3 -B check.py
```
