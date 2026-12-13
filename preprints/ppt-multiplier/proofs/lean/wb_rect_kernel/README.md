# Minimum rank with uniform marginals

This Lean 4.33.1 package proves the exact minimum complex matrix rank compatible with two maximally mixed marginals. It also proves attainment by a positive semidefinite trace-one matrix. The mathematics corresponds to the rank problem in §2 of `results/wb-spin-separability/rectangular/main.tex`, snapshot `ea6d33fc61248bd25c778f140b430354356a3739e3cdc1b896cea8a1d3168719`.

## Scope and statements

Import `Rect`. The theorem names below use that namespace. [minimum_rank](Rect.lean) proves, for every pair of positive natural numbers \(a,b\),

\[
\min_M \operatorname{rank}_{\mathbb C} M
=\left\lceil\frac{a^2+b^2-\gcd(a,b)^2}{ab}\right\rceil .
\]

Here \(M\) is an actual Mathlib matrix indexed by \(\operatorname{Fin}(a)\times\operatorname{Fin}(b)\) on each side. [Uniform](Rect/Frame.lean) means \(\sum_j M_{ij,kj}=\delta_{ik}/a\) and \(\sum_i M_{ij,i\ell}=\delta_{j\ell}/b\). [rank_lower](Rect.lean) assumes only these equations. [attained](Rect.lean) supplies equality and also proves `M.PosSemidef` and `M.trace = 1`. The base package addresses complex positive attainment. The manuscript's extra real-entry refinement is outside the base statement.

[matrix_iff and state_iff](Rect.lean) give the exact existence criteria with a rank bound \(r\), including \(r=0\). Both criteria are \(a^2+b^2\le rab+\gcd(a,b)^2\). [threshold_edge](Rect.lean) gives the exact value \(r\) for \(b=ra\), and [three_five](Rect.lean) proves the minimum three in dimensions \(3,5\) even though the ratio ceiling is two.

## How the proof works

1. [Factor](Rect/Factor.lean) takes an orthonormal basis for the range of any complex matrix. The resulting image coordinates give a rank factorization. For idempotents they also give a splitting \(UV=E,\ VU=I\) and prove \(\operatorname{tr}(E)=\operatorname{rank}(E)\). If \(E\) is Hermitian, the same splitting satisfies \(V=U^*\).
2. [Bridge](Rect/Bridge.lean) reshapes the two arbitrary factors into stacks \(C,D\) with \(DC=I_b\) and \(\operatorname{tr}_r(CD)=(b/a)I_a\). The reverse construction yields a matrix of rank at most \(r\), positive if \(D=C^*\).
3. [Swap](Rect/Swap.lean) exchanges dimensions. [Reflection](Rect/Reflection.lean) splits \(I-CD\), replacing \(b\) by \(ra-b\) and preserving the adjoint property when present.
4. [Intervals](Rect/Intervals.lean) and [Matching](Rect/Matching.lean) give the bulk solution from integer interval overlaps, with each entry assigned the color \(i+j\bmod r\). The two Gram identities are proved entry by entry.
5. [Arithmetic](Rect/Arithmetic.lean) proves the reflection identities and the ceiling criterion. [Criterion](Rect/Criterion.lean) performs the descent in \(a+b\) simultaneously for the general lower bound and the positive construction.

## Replay

Use Python 3.9 or later, Lean 4.33.1 and the manifest's pinned dependency cache. Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. With the repository cache already installed, run from this directory

```sh
mkdir -p .lake
if [ ! -e .lake/packages ]; then
  ln -s "${PACKAGES:?Set PACKAGES to the absolute path of the dependency cache}" .lake/packages
fi
python3 -B check.py
python3 -B check.py --fresh-source --axioms-only
```

[check.py](check.py) verifies all dependency Git revisions and tracked cleanliness, inventories the inputs, scans Lean sources, builds, prints the main definitions and statements, checks 77 named theorem axiom reports and checks the union of axiom dependencies over all 137 local constants, including 106 theorem constants. It verifies exact kernel replay coverage using `lake env leanchecker --verbose Rect`. The imported dependency cache is reused.

[AUDIT.log](AUDIT.log) records successful replay of all ten local modules. [CLEAN.log](CLEAN.log) records the second run in a fresh source copy without any local project build cache. Both reports have the same input hashes, theorem statements and exact axiom union `propext`, `Classical.choice` and `Quot.sound`. The later Schmidt-number extension is a separate child package and does not enter this proof.
