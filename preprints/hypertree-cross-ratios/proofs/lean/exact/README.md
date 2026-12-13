# A full two-point complex fiber on 17 labels

This Lean 4.33.1 project extends the [hypertree counterexample](../README.md). The target is part 1 of the main theorem of the original research draft at SHA256 `688b7cb7778b0360422ff0a68991b7dd4ac06894607ed00e4f2d5d107a893b3a`.

[`TwoPoint.exact_fiber`](TwoPoint.lean) identifies the entire fiber over the recorded value of P, among all labelled complex configurations modulo GL₂ and individual nonzero column scalings. The fiber is the set consisting of P and Q modulo this relation. Its cardinality is exactly two and both points have rational representatives. The same statement includes irreducibility of the 15-triple table and noninjectivity of the map. The parent supplies both rational witnesses and the quotient construction. No genericity or rationality assumption is imposed on a competing configuration.

## Proof in brief

**Fix the edge brackets.** Write B for unsigned incidence. [Lattice.lean](TwoPoint/Lattice.lean) and [Tree.lean](TwoPoint/Tree.lean) lift the vertex vectors 2e₀ and eᵢ−e₀ to integer edge vectors u and vᵢ. Use 04 + 05 − 45 for u, start with v₀ = 0 and propagate along a spanning tree by vⱼ = ij − u − vᵢ. Here ij denotes the unit vector for the unoriented edge with endpoints i,j.

For representatives V and W with equal data, let R(w) be the ratio of their monomials, W over V. It depends only on Bw because w−w′ is balanced whenever Bw = Bw′. On each edge ij the bracket ratio therefore equals R(u)R(vᵢ)R(vⱼ). Every factor is nonzero. Scale each W column by R(vᵢ)⁻¹ and the first row by R(u)⁻¹. [Gauge.lean](TwoPoint/Gauge.lean) and [Normalize.lean](TwoPoint/Normalize.lean) prove that this yields a representative with exactly the brackets of V on every edge. No extraction of roots is needed.

**Reduce to four labels.** On every listed triple (a,b,c), the reference brackets satisfy $p_{ac}=p_{ab}$ and $p_{bc}=-p_{ab}$. Plücker gives $z_c=z_a+z_b$ for any row $z_j=p_{ij}$ of the normalized configuration. In [Additive.lean](TwoPoint/Additive.lean) these relations determine the row from labels 0,1,5,9. For a direct check, let $E_t=z_c-z_a-z_b$ for triple number t, starting at zero in printed order. Then

```
2(z₂ − z₁ − z₀) = E₀ + E₂ + E₄ + E₅ − E₆ − E₇ + E₉ − E₁₀.
```

Once z₂ is determined, single equations recover the remaining values in order 3,4,7,10,11,12,13,14,15,16,6,8.

**Solve the quadratic.** Put p = p₀₁. Since z₄ = z₅−z₀ and z₁₂ = z₉+z₁+z₀, the edge p₄,₁₂ = −17 forces p₅₉ = p−7 using p₀₅ = p₀₉/2 = p₁₅/2 = p₁₉ = 2. Plücker on 0,1,5,9 gives p(p−7) + 12 = (p−4)(p−3) = 0. Thus the rows at 0 and 1 coincide with the two corresponding rows of P or of Q. These rows determine the entire projective point because columns 0 and 1 are independent. [Anchors.lean](TwoPoint/Anchors.lean) reconstructs the common change of basis explicitly and [Quadratic.lean](TwoPoint/Quadratic.lean) proves the two alternatives.

The result counts the complex points of this particular fiber. Scheme structure, generic degree, other fibers and the larger constructions are outside this package.

## Reproduction

Use this directory with the parent and its pinned dependency cache. The only mathematical imports outside this package are the parent and Mathlib. In this workspace the following commands reproduce the audit.

```sh
mkdir -p .lake
test -e .lake/packages || ln -s ../../.lake/packages .lake/packages
python3 -B check.py
python3 -B check.py --fresh-source
```

The audit verifies the frozen parent log and all 14 hashed inputs before and after checking this child. The parent audit replayed all nine parent modules. Both child runs build with warnings as errors and use leanchecker on every child module. The fresh run rebuilds both layers in a source-only temporary directory with the shared dependency cache. Both logs record all child input hashes, definitions, theorem signatures, explicit theorem dependencies and the transitive axiom census for all child constants.

Both reports agree on the full source inventory and declaration checks. All 8 new modules passed leanchecker. The census covered 74 installed constants, including 60 theorem constants. The exact transitive axiom union was `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | SHA256 |
| --- | --- |
| [AUDIT.log](AUDIT.log) | `00ec918f7964e57078b12fe1477bd3738caa1ec7f2aa102b1201815096fe6cdd` |
| [CLEAN.log](CLEAN.log) | `68029a5400d73a1486ab8b9d577b64d4991ae2610ab1d46543e03cb6a5a75359` |
