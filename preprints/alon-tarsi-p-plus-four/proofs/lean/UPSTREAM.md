# Latin squares in Lean

Lean 4 formalisations of results on Latin squares, written alongside my papers. Each paper has its own library; `Common` holds shared definitions. All
proofs are checked by the Lean kernel; there is no `sorry`, and the main theorems use only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

Lean `v4.34.0`, Mathlib `v4.34.0`.

```
lake exe cache get        # Mathlib binaries (first time only)
lake build                # checks all proofs
lake env lean Verify.lean # prints the main statements and their axioms
```

## BW315: Conjecture 3.15 of Best and Wanless

Paper: N. Juenemann, *Conjecture 3.15 of Best and Wanless holds for all Latin squares* (preprint). Tag `bw315-v1` is
the version cited in the paper.

For a Latin square `L` of order `n`, rows `a, b` and columns `c, d`,
`t_ac + t_bc + t_ad + t_bd ≡ 0 (mod 4)`, where `t_rc` is the number of transversals of the Latin array obtained by
deleting row `r` and column `c`. This was conjectured by D. Best and I. M. Wanless, *Parity of transversals of Latin
squares*, Algebraic Combinatorics 3 (2020), 539-557, Conjecture 3.15.

A Latin square of order `n` is a function `L : Fin n → Fin n → Fin n` (`L i j` is the symbol in row `i` and column
`j`) that is injective in each row and each column (`BW315.IsLatinSq`). `BW315.tN L r c` is the number of permutations
`σ` with `σ r = c` whose cells `(i, σ i)`, `i ≠ r`, carry distinct symbols; these are the transversals of `L(r | c)`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `BW315.bw315` (odd order `bw315_odd`, even order `bw315_even`) | `Main.lean`, `Odd.lean` |
| Proposition 1.2 | `BW315.QR_modEq` | `Odd.lean` |
| Proposition 1.3 | `BW315.QR_sub_modEq_even` | `Main.lean` |
| Corollary 1.4 | `BW315.nm_additive_even` (first part), `BW315.QR_additive_even` | `Decomposition.lean` |
| Lemma 3.1 (modulo 4) | `BW315.types_mod4` | `Odd.lean` |
| Lemma 3.2 | `BW315.QC_line`, `BW315.QS_line` | `Odd.lean` |
| Lemma 3.3 | `BW315.bwe_four_sum`, `BW315.bwe_iff` | `Reduction.lean` |
| Lemma 3.4 | `BW315.QR_eq`, `BW315.NM_eq` | `Odd.lean` |
| Lemma 3.5 | `BW315.compl_identity` (odd `n`), `BW315.compl_identity_int_even` (even `n`) | `Odd.lean`, `EvenComplement.lean` |
| Lemma 3.6 | `BW315.adjugate_modEq_two_of_even_sums` | `EvenComplement.lean` |
| Section 5, 312-conjugate | `BW315.NM_K1_modEq` | `Conjugation.lean` |

Lemma 3.1 is formalised in the form used in the proofs, modulo 4. The signed counts `Q_R(r, c)` and `ν(r, c, s)` of
the paper are `BW315.QR L r c` and `BW315.NM L r c s`.

## AlonTarsiOrders: the Alon-Tarsi conjecture at orders 26, 94 and 118

Paper: N. Juenemann, *The Alon-Tarsi conjecture at orders 26, 94 and 118* (preprint). The tag `alon-tarsi-26-v1` will
mark the version cited in the paper.

For a prime `p ≥ 5` and `n = p + 3`, `D_n = n! (n-1)! U_n` with `U_n = p V` and `V ≡ -6 (4 K_6(p) - 5) (mod p)`, where
`K_6(p) = Σ_{j<p} j! 6^(-j)`. If `4 K_6(p) ≢ 5 (mod p)`, then `p³` divides `D_n` exactly and the Alon-Tarsi conjecture
holds for `n`; `p = 23` gives the order 26. For the orders 94 and 118 the paper computes two residues of the full-layer
polynomial `A_4(N, 1)`; here these residues are hypotheses (`FullLayerResidue94`, `FullLayerResidue118`), and the
formalisation derives `D_94 ≠ 0` and `D_118 ≠ 0` from them.

Latin squares are maps `Fin n → Fin n → Fin n` with injective rows and columns (`LatinSquare.IsLatin`). `D_n` is
`DeterminantFormula.signedLatinCount n`, the sum over all Latin squares of the product of the signs of the symbol
permutations; `L_n^re - L_n^ro` is `DeterminantFormula.alonTarsiNumber n` and `L_n^e - L_n^o` (row and column signs)
is `AlonTarsiOrders.alonTarsiEvenOdd n`. In the namespace `AlonTarsiOrders`: `U_n` is `unipotentSignedCount n`, `g_n` is
`ladderPoly n`, `j_n` is `circuitPolyStar n`, `J_n` is `circuitPolyLoops n`, `A_k(N, a)` is `fullLayerPoly k N` (a
polynomial in `a`), `S_k(N)` is `symmetricLayerSum k N` and `K_c(p)` is `kurepaSum c p` (in `ZMod p`). Congruences
modulo `p` between integer polynomials are equalities in `(ZMod p)[X]`. Names below are in `AlonTarsiOrders` unless
qualified.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `unipotentSignedCount_add_three` with `theoremFiveSix`, `alonTarsi_add_three_uncond` | `MainTheorems.lean`, `OrderTwentySix.lean` |
| Corollary 1.2 | `alonTarsi_26`, `alonTarsiEvenOdd_26_ne_zero` | `OrderTwentySix.lean`, `Janssen.lean` |
| Theorem 1.3, given the residues of Theorem 7.15 | `alonTarsi_ninetyFour`, `alonTarsi_oneHundredEighteen`, `alonTarsiEvenOdd_94_ne_zero`, `alonTarsiEvenOdd_118_ne_zero` | `MainTheorems.lean`, `Janssen.lean` |
| Theorem 1.4, first statement | `unipotentSignedCount_modEq_two` | `LadderReduction.lean` |
| Section 1: Janssen's identity, `D_n = 0` for odd `n ≥ 3` | `janssen_sign_identity`, `alonTarsiEvenOdd_eq`, `signedLatinCount_eq_zero_of_odd` | `Janssen.lean`, `Unipotent.lean` |
| Lemma 2.1 | `Multidigraph.circuitPoly_eq_mul_deleteArc`, `circuitPolyLoops_eq` | `CircuitPolynomial.lean` |
| Lemma 2.2, second statement | `coeff_det_pow_univ`, `coeff_det_pow` | `CircuitDet.lean` |
| Lemma 2.3 | `circuitPolyStar_eval_neg_eq_zero`, `circuitPolyStar_eq_mul_ladderPoly`, `natDegree_ladderPoly`, `diagSignedCount_eq_ladderPoly` | `CircuitDet.lean` |
| Lemma 2.4 | `DeterminantFormula.ldf_signedLatinCount_eq_alonTarsi`, `diagSignedCount_eq`, `unipotentSignedCount_eq_ladderPoly`, `signedLatinCount_eq_unipotent` | `Common/DeterminantFormula.lean`, `Unipotent.lean`, `CircuitDet.lean` |
| Theorem 3.1 | `circuitPolyLoops_add_modEq`, `map_circuitPolyLoops_prime` | `Lucas.lean` |
| Corollary 3.2 | `map_ladderPoly_add`, `pow_dvd_map_ladderPoly_add` | `LadderReduction.lean` |
| Proposition 4.1 | `ladderPoly_eval_modEq` | `LadderReduction.lean` |
| Lemma 5.1 | `ladderPoly_eval_neg_eq` | `LadderSum.lean` |
| Lemma 5.2 | `natCast_sq_mul_card_isArborescence_eq_det_fin` | `MatrixTree.lean` |
| Lemma 5.3 | `det_smul_one_sub_outLaplacian` | `ForestExpansion.lean` |
| Lemma 5.4 | `lambdaSumW_arcSet` | `ClassificationWeights.lean` |
| Theorem 5.5 | `theoremFiveSix`, `pairSum_eq_ladderS`, `ladderS_eq_leibniz`, `leibnizSum_eq_coeff` | `OrderTwentySix.lean`, `Classification.lean`, `ClassificationSeries.lean` |
| Theorem 6.1 | `ladderPoly_add_three_eval_neg_two` with `theoremFiveSix` | `MainTheorems.lean` |
| Lemma 7.1 | `ladderPoly_fullLayer_zmod`, `ladderPoly_fullLayer_modEq` | `FullLayerReduction.lean` |
| Lemma 7.2 | `fullLayer_eval_one`, `fullLayer_derivative`, `fullLayer_latin` | `FullLayers.lean` |
| Corollary 7.3 | `fullLayer_corollary`, `fullLayer_corollary_zmod`, `fullLayer_corollary_exact` | `MainTheorems.lean` |
| Theorem 7.4 | `pairing_formula`, `fullLayer_pairing` | `Pairing.lean` |
| Theorem 7.5 | `fullLayer_congruence`, `prime_dvd_fullLayer` | `PairingCongruence.lean` |
| Theorem 7.14, last step | `signedLatinCount_add_five` | `MainTheorems.lean` |
| Proposition A.1 | `ladderPoly_eval_modEq_two` | `LadderReduction.lean` |

Files are in `AlonTarsiOrders/` unless a path is given. Some statements have a different but equivalent form: Theorem 5.5
is proved for a series `ladderS` that `ladderS_eq_leibniz` rewrites into the form of the paper, the sum (5.2) is
evaluated through powers of transfer matrices instead of the list of components in Section 5.4, and Lemma 2.3 uses
the signed count of Latin squares with constant diagonal instead of a coefficient of `det(X)^(n-1)`. Not formalised:
the logarithmic identity in Lemma 2.2, Remark 2.5, Lemma 7.6, Section 7.4 (Lemmas 7.7 to 7.10, Proposition 7.11),
Lemma 7.12, Theorems 7.13 and 7.14 (except the last step), the two residues of Theorem 7.15, Section 8, Appendix A beyond
Proposition A.1 and the second statement of Theorem 1.4.

## License

Copyright (c) 2026 Nils Juenemann. Released under the Apache License 2.0, see `LICENSE`.
