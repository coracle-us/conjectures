# Unimodular coefficients and multiplicity at one

A standalone Lean 4.33.1 / Mathlib project. No dependency on other research proofs. Theorem declarations concern actual complex polynomials and Mathlib's rootMultiplicity.

* [PhaseOne.Theorem](PhaseOne/Theorem.lean) proves `PhaseOne.multiplicity_at_one`. For every degree $d$ and $m$ satisfying $32m^2\le d+1$, there is a nonzero complex polynomial $F$ of degree exactly $d$ with $|[X^j]F|=1$ and $|[X^j]F-i^j|\le1/3$ for all $0\le j\le d$, divisible by $(X-1)^m$. Its multiplicity at 1 is at least $m$.
* [PhaseOne.Upper](PhaseOne/Upper.lean) proves `PhaseOne.multiplicity_upper`. Every polynomial with all coefficients through its degree unimodular has squared multiplicity at 1 less than six times its length.
* [PhaseOne.Maximum](PhaseOne/Maximum.lean) proves `PhaseOne.optimal_order`. For each degree $d$ the maximum $M$ over the class is attained. It satisfies $M^2<6(d+1)$ and $d+1<32(M+1)^2$. For $d+1\ge32$ it also satisfies $d+1<128M^2$. These finite inequalities imply square-root growth. The stronger classical upper coefficient of Krasikov is outside this project.

## Argument

1. [Differences](PhaseOne/Differences.lean) defines a low-degree sequence by the vanishing of its forward difference of specified order. Left and right weighted difference operators act by a scalar modulo the preceding space. [Samples](PhaseOne/Samples.lean) restricts to the finite grid and splits a vector by orthogonal projection.
2. [Energy](PhaseOne/Energy.lean), [Trace](PhaseOne/Trace.lean) and [Small](PhaseOne/Small.lean) calculate two weighted energies. On the orthogonal increment of order $k$ each equals $(2k+1)$ times the squared norm. Summing the bounds in an orthogonal decomposition costs $\sum_{k<m}(2k+1)=m^2$. This simultaneously controls endpoints and differences. Shortening the interval gives pointwise bounds. The proof avoids any special-function formulas.
3. [Carrier](PhaseOne/Carrier.lean) and [Alternate](PhaseOne/Alternate.lean) bound the projection of the quarter turns by $13/50$ and the alternating compression by $1/4$. [Cayley](PhaseOne/Cayley.lean), [Adjustment](PhaseOne/Adjustment.lean) and [Solve](PhaseOne/Solve.lean) obtain a contraction with factor $11/12$ on the radius-$2/3$ ball. [Theorem](PhaseOne/Theorem.lean) converts the binomial moments by Taylor translation.
4. [Test](PhaseOne/Test.lean) proves the moment obstruction in the opposite direction, using multiplication by $X-1$ as the adjoint of the forward difference. [Pulse](PhaseOne/Pulse.lean) constructs a Fejér kernel by a real three-term recurrence and a conserved quadratic form. [Upper](PhaseOne/Upper.lean) bounds the off-peak total by an elementary telescoping sum. [Maximum](PhaseOne/Maximum.lean) combines both sides without a hidden nonemptiness or maximization hypothesis.

The verification covers the construction, attainment of the maximum and both finite growth inequalities. The coefficient displacement is at most 1/3 in Lean. The strict improvement at the fixed point, the sharper classical upper bound, genericity, algebraicity, computational complexity and the application to first-order drift conditions use written arguments.

## Replay

Pinned Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a clean copy with the pinned dependency checkouts and compiled cache available in `.lake/packages` run

~~~sh
python3 -B check.py --fresh-source
~~~

The checker validates all pinned tracked inputs against dependency fingerprints, verifies the toolchain, scans code for bypasses, creates a fresh project copy and runs `lake build` and `lake env leanchecker --verbose PhaseOne`. It checks the complete module inventory and every declaration including private and generated constants for axiom dependencies. The allowed union is exactly `[propext, Classical.choice, Quot.sound]`. Fingerprints cover the tracked sources. As with ordinary builds, the installed Lean toolchain and cached dependency binaries belong to the environment.

[Full audit](AUDIT.log) and [second clean run](CLEAN.log).
