# An irreducible hypertree with noninjective graphical cross-ratios

This standalone Lean 4.33.1 project formalizes the finite 17-label example from the original research draft read at SHA256 `688b7cb7778b0360422ff0a68991b7dd4ac06894607ed00e4f2d5d107a893b3a`. It also verifies irreducibility of the 22-label incidence table.

## Main statement

[`Hypertree.Block17.counterexample`](Hypertree/Witness.lean) proves all of the following together.

* The specified 15 distinct triples on `Fin 17` form an irreducible hypertree. Both expansion inequalities quantify over arbitrary subfamilies.
* The two displayed projections give rational column representatives `P` and `Q` over ℂ. Each of their columns is nonzero and every two distinct columns have nonzero determinant.
* Every graph edge has exactly the same oriented determinant for both representatives. Their cross-ratios on labels 0, 1, 2, 3 are 3/4 and 6/7.
* The two points differ modulo a common invertible linear transformation and arbitrary individual nonzero scalings. They have the same value for every balanced integral monomial, so the map on the quotient fails to be injective.

[Projective.lean](Hypertree/Projective.lean) defines the quotient and proves invariance of the cross-ratio. [Monomial.lean](Hypertree/Monomial.lean) defines edges as pairs with ordered endpoints sharing a triple. The lattice is the kernel of unsigned incidence over ℤ. The monomial map descends to the actual quotient by a double-counting argument, including negative powers. The codomain uses ℂ-valued functions on the entire lattice. The representatives use the draft's four signed rows. Integer arithmetic computes 12 times the projected second coordinate and then divides by 12 in ℂ.

This package establishes the collision. The [companion proof](exact/README.md) establishes the exact size of this fiber. Generic injectivity, reducedness, glued examples and quantum applications are outside both proofs.

## Dimension certificate for both incidence tables

[Core.lean](Hypertree/Core.lean), [Dimension.lean](Hypertree/Dimension.lean) and [Expansion.lean](Hypertree/Expansion.lean) use the following argument. Index rows in the printed order, labels starting at zero. Put xᵢ = i. For each triple (a,b,c), the corresponding row of A has entries b−c, c−a and a−b at a,b,c respectively and zero elsewhere. Delete columns 0 and 1 to obtain the square matrix B. Insert two leading zero rows above B⁻¹ and multiply by N to get an integer matrix D. The Lean files store D by columns.

| Labels | Rows | det B | N | Distinct slopes per omitted row |
| ---: | ---: | ---: | ---: | ---: |
| [17](Hypertree/Block17.lean) | 15 | 4165344000 | 8677800 | 14 |
| [22](Hypertree/Block22.lean) | 20 | −277714666886400 | 964287037800 | 19 |

The certificate checks AD = N I with N nonzero. For each k the slopes (D[b,k] − D[a,k])/(b−a) over all rows (a,b,c) other than row k are pairwise distinct. Lean checks their cross-products directly as integers.

Take a proper subfamily S with at least two triples and vertex union U. The rows in S restricted to U have rank |S| by the corresponding columns of D. Choose any omitted k. The restrictions of 1, x and D[:,k] lie in the kernel of those rows. They are independent because subtracting coordinates b and a in a linear relation for any two selected triples gives a nonsingular two-variable system by the slope check. Rank-nullity over ℚ now yields |U| ≥ |S|+3. A singleton has three vertices and the full table covers every vertex, giving the remaining inequalities. Every vertex is covered at least twice.

[`certificates.py`](certificates.py) independently reconstructs B⁻¹, its common denominator and det B by exact rational elimination, checks the two certificate conditions, and compares its integer literals with the Lean tables. The Lean proof uses just the displayed integer identities and the slope tests. It has no premise about the inverse algorithm, printed determinant or minimality of the denominator.

## Reproduction and trust boundary

The dependency revisions are pinned by [lake-manifest.json](lake-manifest.json), with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Use the pinned packages, including their compiled cache, at `.lake/packages`. No other mathematical project or manuscript file is imported. The local audits used a link to the existing dependency cache. Run from this directory.

```sh
python3 -B check.py
python3 -B check.py --fresh-source
```

Each audit checks dependency revisions and tracked-file cleanliness, scans all Lean sources for forbidden shortcuts, runs the rational arithmetic comparison, builds with warnings as errors, prints declarations and all explicit theorem dependencies, and collects axioms transitively for every project constant including generated names. It replays every project module with `leanchecker --verbose`. The fresh run copies the listed inputs to an empty project directory and shares only the dependency cache. Both logs record SHA256 hashes of all proof and audit inputs. The finite calculations use Lean kernel reduction. The Python arithmetic checks provide independent reproduction and supply no proof terms.

Both reports agree on the full source inventory and declaration checks. All 9 new modules passed leanchecker. The census covered 234 installed constants, including 135 theorem constants. The exact transitive axiom union was `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | SHA256 |
| --- | --- |
| [AUDIT.log](AUDIT.log) | `957ebd644d36601b8af3be58438e725940178fa6f319464e96067155f31029b9` |
| [CLEAN.log](CLEAN.log) | `3e177b2c7b33403abb6e6ad0e59380a7089b7bad47ea49cc52c66945366ac34e` |
