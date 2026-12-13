# Both Schmidt numbers on the two-sector line

This package extends the [frozen rectangular rank package](../README.md) by a single directed dependency. It proves the line statement in Theorem `th:main` of `results/wb-spin-separability/rectangular/main.tex`. The proof was developed against the line formula in snapshot `ea6d33fc61248bd25c778f140b430354356a3739e3cdc1b896cea8a1d3168719` and checked against the statement in `60f1e0f8c3724a6a46a54c9156286853344661030bb4291efc74032402aedf2c`.

## Statements

Import `Schmidt`. All names here are in that namespace. [line](Schmidt/Line.lean) defines
\[
\rho_p=(1-p)Q_a\otimes Q_b+pP_a\otimes P_b,
\qquad P_j=\operatorname{vec}(I_j)\operatorname{vec}(I_j)^*/j,
\qquad Q_j=(I-P_j)/(j^2-1).
\]
The [box](Schmidt/Box.lean) operation puts these pair factors into party order with indices \(((i,j),(k,\ell))\). The two parties have dimension \(ab\) each. [pt](Schmidt/Cone.lean) exchanges the second party's row and column indices. [Ensemble and number](Schmidt/Normalized.lean) use finite pure-state ensembles, real strictly positive probabilities summing to one, unit Frobenius norm for every ket matrix, and the actual complex matrix rank. Zero terms can be discarded. `Exact.least` proves the minimum is attained whenever an `Exact` theorem applies.

For \(2\le a\le b\), write \(p_*=(ab+b-a)^{-1}\) and \(R=\lceil(a^2+b^2-\gcd(a,b)^2)/(ab)\rceil\).

- [ppt_iff](Schmidt.lean) proves for every real \(p\) that \(\rho_p\) is positive semidefinite, trace one and PPT exactly when \(0\le p\le p_*\).
- [schmidt_numbers](Schmidt.lean) computes both minima on that interval. The pair is \((1,1)\) at \(p=0\), also \((1,1)\) throughout for \(a=b\), and \((R,2)\) for \(a<b\) and \(p>0\).
- [positive_line_pair and line_zero_exact](Schmidt.lean) give the corresponding upper and lower bounds together, including existence of the ensembles. [three_five](Schmidt.lean) checks the pair \((3,2)\) at \(a=3,\ b=5,\ p=1/17\).
- [line_exact](Schmidt.lean) gives the original value \(R\) in the larger range \(0<p\) and \(pab\le 1\), with no dimension ordering required. [line_lower](Schmidt/Support.lean) applies to all positive \(p\).

These theorems concern the stated line of operators. The classification over the entire invariant PPT polytope, the other Schmidt sublevel sets, positive-definite intermediate values and quantitative witnesses are outside this package.

## Why the twirl is finite

[Hull](Schmidt/Hull.lean) uses Carathéodory's theorem and compact probability simplices to prove compactness of the actual convex hull of a compact set. [Energy](Schmidt/Energy.lean) proves compactness of the unitary group and uniqueness of a minimum-Frobenius-norm point on a convex set. [finite_twirl](Schmidt/Twirl.lean) chooses that minimum in the convex hull of the two-pair Werner orbit. Every local conjugation keeps it inside the hull and preserves its norm. Uniqueness gives invariance, and the theorem returns a finite set of unitaries and strictly positive probabilities. The mixture may depend on the input.

[Covariance](Schmidt/Covariance.lean) proves how this action transforms vectorized kets before and after partial transpose. Both rank bounds are preserved. [Commutant](Schmidt/Commutant.lean) uses a one-coordinate phase, permutations and a two-coordinate mixer to prove that the single-pair commutant is spanned by the identity and the flip. [Werner](Schmidt/Werner.lean) applies this to blocks in the other pair. [Moments](Schmidt/Moments.lean) proves the trace and three swap expectations determine any invariant operator uniquely. This makes the twirl an exact ensemble construction.

## Lower bound and attainability

[Contractions](Schmidt/Contractions.lean) gives the two maximally entangled contractions of a ket projector as the projectors of its matrix partial traces. [Support](Schmidt/Support.lean) proves every summand of every ensemble on the line has partial traces proportional to the respective identities. For positive \(p\) at least one summand has nonzero trace, so dividing its matrix by that trace gives an instance of the unrestricted rectangular rank theorem.

[Positive](Schmidt/Positive.lean) bounds the squared Frobenius norm of a positive trace-one matrix by testing the antisymmetric sector of its tensor square. A mixed swap sector gives PPT necessity. [Upper](Schmidt/Upper.lean) uses the rectangular positive witness and the unused trace on the separable zero endpoint, with weights verified before twirling. On the transposed side [Vertices](Schmidt/Vertices.lean) supplies three rank-one kets and a rank-two ket. Their mixture and twirl prove the transpose upper bound. Preservation of rank-one ensembles under partial transpose gives the corresponding lower bound for \(a<b\).

## Replay

Use Python 3.9 or later, Lean 4.33.1 and the cached dependency revisions of the parent package. Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. Keep the frozen [parent log](../AUDIT.log) in place. With `../.lake/packages` available, run from here

```sh
mkdir -p .lake
if [ ! -e .lake/packages ]; then
  ln -s ../../.lake/packages .lake/packages
fi
python3 -B check.py
python3 -B check.py --fresh-source --axioms-only
```

[check.py](check.py) checks the parent's frozen inventory, dependency revisions, tracked cleanliness, local input hashes and Lean sources. It builds, prints 17 definitions and 20 principal statements, prints all 214 named theorem axiom dependencies, checks all 364 local constants including 304 theorem constants, and checks exact coverage by `lake env leanchecker --verbose Schmidt`. The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`. Imported dependency artifacts are reused.

[AUDIT.log](AUDIT.log) records all 20 modules replayed successfully. [CLEAN.log](CLEAN.log) records an independent source build using fresh copies of both projects and no local build cache. The theorem statements, input hashes and axiom reports agree between runs.
