# Play A Oracle Differential Audit Report

- **Auditor**: `mega-oracle`
- **Cohort**: All 15/15 Play A targets (`A1-1`–`A1-7` unchecked; `A2-1`–`A2-8` formula/table/high-blast) from [PREREGISTERED_COHORT.json](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT.json)
- **Repository**: `formal-papers-audit/repos/formal-papers/`
- **Standalone Exact Differential Suites** (zero floats; pure `int`, `Fraction`, and exact algebraic/group arithmetic):
  - [test_fast_batch.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/test_fast_batch.py)
  - [test_remaining_batch.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/test_remaining_batch.py)
- **Overall Finding**: **0 bugs / 0 contradictions / 0 counterexamples** found across all 15 targets (both differential test suites pass with 0 failures). One cohort metadata anomaly confirmed: **`A1-1` (`MomentCurve.lean`) contains no `megatheorem` declaration** (unconditionally proved under standard Lean axioms; `"pillar"` matched a docstring at line 14).

---

## Executive Summary Table (15 / 15 Targets)

| ID | Target `megatheorem` (File & Line) | Literature / Formula Audit | Helper Modules Audited | Exact Differential Tests | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `A1-1` | *None* ([MomentCurve.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean#L14) docstring only) | Unconditional proofs of `IsUpperGaleEven`, `facetPoly`, `exists_momentCurve_separating_billeraLeeFacets` | Combinatorial moment-curve defs in file | Checked file has 0 `megatheorem` decls | **Clean (No `megatheorem`)** |
| `A1-2` | `Nat.alfordGranvillePomerance_primesMod` ([ExceptionalModuliPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/CarmichaelNumber/ExceptionalModuliPillar.lean#L759)) | AGP (1994) Thm 2.1, $0 < B < 5/12$, `HasExceptionalModulusPrimes B` + `B ≥ 1` sharpness | `Progression.lean` (`HasExceptionalModulusPrimes`, `primesMod`), `gluedQuadraticResidues`, `gluedQRPrimes` | `gluedQuadraticResidues` exact count `= φ(L')/2^ω(L')` across coprime `M, d, L'` | **Clean** |
| `A1-3` | `re_eq_half_of_LFunction_eq_zero` ([GeneralizedRiemannHypothesis.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean#L272)) | Dirichlet GRH `0 < Re(s) < 1 → Re(s) = 1/2` (explicitly scoped to Dirichlet characters) | `DirichletQuasi.lean` (`QuasiRiemannHypothesis`, `σ₀ < 0` trivial-zero sharpness) | Checked equivalences at `σ₀ = 1/2` & deleted Euler factor zero at `s = 0` | **Clean** |
| `A1-4` | `ModularForm.muller_gramReprCount_sq_sum_higher` ([MullerPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/QuadraticForm/MeanSquare/MullerPillar.lean#L56)) | W. Müller (1992) Thm 6.1, `m ≥ 3`, error exponent `(m-1)(4m-5)/(4m-3)` | `MeanSquare/Defs.lean` (`intGramQuad`, `IsPrimitiveEvenPosDefGram`, `mullerBinaryConst`) | `Q = 2·I₃` `r₃(1..5) = [6,12,8,6,24]`, mean-square ratio `17489/600` | **Clean** |
| `A1-5` | `milinovich_ng_off_diagonal_zero_moment` ([MilinovichNgPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/RiemannZeta/ZetaDerivativeMoments/MilinovichNgPillar.lean#L1236)) | Milinovich–Ng (2014) Prop 5.3 with 3 literature fixes (`1/2 ≤ κ₀`, `P₂(X)` with `γ₀, γ₁`, `nonPrincipalErr`) | `ZetaDerivativeMoments/Defs.lean`, `ZeroCounting.lean`, `NonPrincipalKernel.lean` | Coprime `(d,L,N₀)` bijection, `nonPrincipalExpKernel` (`L=2..15`), Gonek `P₂` algebra | **Clean** |
| `A1-6` | `harper_steinhaus_first_moment_bounds` ([AsymptoticPillars.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/SteinhausMultiplicative/AsymptoticPillars.lean#L154)) | Harper (2020) `√x / (log log x)^{1/4}` for `x ≥ 16` (`log log 16 > 1`), clamped corollary for `x ≥ 2` | `SteinhausMultiplicative/Basic.lean` (`steinhausIntervalMoment`, `omegaShell`) | Rational `exp(e) < 16` verification + elementary `J={1},{1,2}` bounds | **Clean** |
| `A1-7` | `babai_graphIso_quasiPolyTime` ([GraphIsomorphismPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Computability/Complexity/GraphIsomorphismPillar.lean#L73)) | Babai (STOC 2016) `⌈2^(C (log₂ L)^c)⌉` with `c ≥ 1, C > 0` | `GraphIsomorphism.lean` (`encodeFinSimpleGraph`, `encodeGraphPair`), `PolynomialTime/Defs.lean` | `encodeFinSimpleGraph` injective on all 12 graphs `n=0..3`, length `n+1+n^2` | **Clean** |
| `A2-1` | `finite_isSimpleGroup_and_natCard_eq_iff` ([OrderClassification.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/Classification/OrderClassification.lean#L62)) | CFSG bijective classification + exact sporadic & Lie-type expected orders | `Classification/Basic.lean`, `ExpectedOrder.lean` (26 sporadics, `centerOrder`, `chevalleyOrder`) | All 26 ATLAS sporadic orders + Lie-type isomorphism spot checks | **Clean** |
| `A2-2` | `matveev_reducedDegree_linearForm_log` ([Matveev.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/DiophantineApproximation/Matveev.lean#L819)) | Matveev (2000) Cor 2.3 reduced-degree `χ ∈ {1,2}` & BMS (2006) Thm 9.4 (`1.4 > e/2`) | `matveevRealityIndex`, `matveevEmbeddingIndex`, `matveevReducedDegree`, `matveevReducedAdditiveConst` | Rational `exp(1)` bounds (`e/2 < 1.4`), `ℚ` / `D_red=3/2` forms, `B=0` sharpness | **Clean** |
| `A2-3` | `burnessGuralnick_primitive_primeOrder_fpr` ([BurnessGuralnick.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/BurnessGuralnick.lean#L175)) | Burness–Guralnick (2022) Thm 1 & Table 1 (`1/p`, `IsAltProductAction`, `p=2 ∧ ≤ 4/7`, `Sp₆(2)^e`, `PSL₂(2^f)^e`) | `FixedPointRatio/Defs.lean` (`IsAltProductAction`, `IsAltSubsetAction`) | Exact BFS/action tests on `M₁₁(11)`, `AGL`, `PSL₂(8)`, `PSL₂(16)`, `Sp₆(2)` (`4/7` & `5/14`) | **Clean** |
| `A2-4` | `biluHanrotVoutier_ge_five` ([BiluHanrotVoutier.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LehmerSequence/BiluHanrotVoutier.lean#L1155)) | BHV (2001) Thm 1.4, `k ≥ 5, k ≠ 6`, 17 sporadic `k ≥ 13` + `k ≤ 12` parametric families | `BiluHanrotVoutierExt.lean`, `RealPrimitiveDivisor.lean`, `LehmerSequence/Defs.lean` | Exhaustive exact `gcd`-stripping search `1 ≤ a < 160, -50 ≤ b < 400, 5 ≤ k ≤ 30, k≠6`: 0 mismatches | **Clean** |
| `A2-5` | `koutschanKauersZeilberger_qTSPP` ([SymmetricPlanePartition.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SymmetricFunction/BoxPartition/SymmetricPlanePartition.lean#L353)) | KKZ (2011) `q`-TSPP polynomial identity in `ℤ[X]` | `BoxPartition/Basic.lean`, `HabiroRing/QAnalogue.lean` (added to sparse checkout) | Exact `ℤ[X]` polynomial verification for `n = 0, 1, 2, 3, 4` (`T₃(0..4) = 1,2,5,16,66`) | **Clean** |
| `A2-6` | `Group.guralnick_maroti_commutator_bound` ([GuralnickMaroti.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean#L51)) | Guralnick–Maróti (2011) Thm 1.8 `|[G,G]| < n^((7 + log₂ n)/2)` for `n > 1` | `BoundedConjugacy/Basic.lean` (`IsNBFC`), `Neumann` / `CommutingProbability` corollaries | Exact checks on `D_{2m}`, Heisenberg mod `p`, class-2 2-groups, `A₄, S₄, A₅, S₅` | **Clean** |
| `A2-7` | `pach_radoicic_tardos_toth_linear_crossing_le` & `IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le` ([AckermanCrossing.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean#L182-L192)) | PRTT (2006) `24|E| ≤ 6cr + 103(|V|-2)` (`|V|≥3`); Ackerman (2019) `|E|+12 ≤ 6|V|` (`|V|≥4`); `2000/57963 > 1/29` | `KPlanarDrawing.lean` (`IsKPlanar`), `CrossingNumber.lean` (`IsSimpleDrawing`, `IsGoodDrawing`) | Exact `Fraction` tests on `K_n (3..30)`, `K_{m,n} (3..17)`, `K₂`/`K₅` sharpness | **Clean** |
| `A2-8` | `four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi` ([AgostonPalvolgyi.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SimpleGraph/UnitDistance/AgostonPalvolgyi.lean#L680)) | Ágoston–Pálvölgyi (2022) Thm 1 `4|E|³ ≤ 29|V|⁴` + unconditional convex degree bound | `ConvexDegreeBound.lean`, `SmallUnitDistance/Basic.lean` (`IsUnitDistRealizable`) | Exact checks on planar `u(0..14)`, Moser `(7,11)`, `Q₂,Q₃,Q₄`, Lenz `K_{30,30}` in `ℝ⁴` | **Clean** |

---

## Detailed Target Audits

### Cohort A1 (Previously Unchecked Targets)

- **`A1-1` — [MomentCurve.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean)**
  - **Audit**: Inspected lines 1–350 and 1150–1242, plus searched for `megatheorem|pillar`. Line 14 is part of the module docstring (`megatheorem pillar:`); there is **no `megatheorem` declaration** anywhere in the file. All definitions (`IsUpperGaleEven`, `facetPoly`) and theorems (`exists_momentCurve_separating_billeraLeeFacets`) are proved unconditionally under standard Lean axioms.

- **`A1-2` — [ExceptionalModuliPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/CarmichaelNumber/ExceptionalModuliPillar.lean#L759-L760)**
  - **Declaration**: `Nat.alfordGranvillePomerance_primesMod {B : ℝ} (hB_pos : 0 < B) (hB_lt : B < 5 / 12) : HasExceptionalModulusPrimes B`.
  - **Helpers**: Verified `HasExceptionalModulusPrimes` in [Progression.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/CarmichaelNumber/Progression.lean#L551-L558) (`∃ D x₀, exp 2 ≤ x₀ ∧ ∀ x ≥ x₀, ∃ calD, calD.card ≤ D ∧ (∀ d ∈ calD, log x < d) ∧ ∀ n, 1 ≤ n → n ≤ x^B → (∀ d ∈ calD, ¬ d ∣ n) → ∀ b, Int.gcd b n = 1 → ∀ z, n * x^(1-B) ≤ z → π(⌊z⌋₊)/(2 φ(n)) < |primesMod n b z|`) matches AGP (1994) Theorem 2.1, together with the proved sharpness `not_hasExceptionalModulusPrimes_of_one_le` at `B ≥ 1` and `gluedQuadraticResidues` / `gluedQRPrimes`.
  - **Differential Test**: `test_a1_2_exceptional_moduli` verified `|gluedQuadraticResidues M d L' a| = φ(L') / 2^ω(L')` by exact enumeration over coprime `(M, d, L')` with odd squarefree `L' ∈ {1, 3, 5, 15, 21}`.

- **`A1-3` — [GeneralizedRiemannHypothesis.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean#L272)**
  - **Declaration**: `megatheorem re_eq_half_of_LFunction_eq_zero : _root_.GeneralizedRiemannHypothesis`.
  - **Helpers**: Verified scoping in docstrings/corollaries and [DirichletQuasi.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/RiemannHypothesis/DirichletQuasi.lean) (`DirichletCharacter.QuasiRiemannHypothesis`, `ModQuasiRiemannHypothesis`, `GeneralizedQuasiRiemannHypothesis`), equivalence at `σ₀ = 1/2` with `_root_.GeneralizedRiemannHypothesis`, and unconditional `σ₀ < 0` falsity witness via the deleted Euler factor zero at `s = 0` for `trivChar` mod `2`. *(Note: `_root_.GeneralizedRiemannHypothesis` itself lives in `TauCeti`, outside the local checkout.)*

- **`A1-4` — [MullerPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/QuadraticForm/MeanSquare/MullerPillar.lean#L56-L61)**
  - **Declaration**: `ModularForm.muller_gramReprCount_sq_sum_higher {m : ℕ} (hm : 3 ≤ m) {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q)`.
  - **Literature & Helpers**: Matches W. Müller (*Monatsh. Math.* 113, 1992, Thm 6.1): main term `B * x^(m-1)` (`B > 0`) and error exponent `(m - 1)(4m - 5)/(4m - 3)` (e.g. `14/9` at `m = 3`, `33/13` at `m = 4`). Audited `intGramQuad Q x = (∑ x_i Q_{ij} x_j) / 2`, `IsPrimitiveEvenPosDefGram`, `gramReprCount`, and `mullerBinaryConst` (`q=3 -> 6, q=4 -> 4, q=16 -> 3/2`) in `MeanSquare/Defs.lean`. Binary `m = 2` case `muller_gramReprCount_sq_sum_binary` is proved unconditionally.
  - **Differential Test**: `test_a1_4_muller` verified `Q = 2·I₃` (`r₃(1..5) = [6, 12, 8, 6, 24]`) and bounded positive mean-square ratio `17489/600` at `N = 120`.

- **`A1-5` — [MilinovichNgPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/RiemannZeta/ZetaDerivativeMoments/MilinovichNgPillar.lean#L1236-L1267)**
  - **Declaration**: `milinovich_ng_off_diagonal_zero_moment` (`hRH` for classical `riemannZeta`).
  - **Literature & Fixes**: Verified the three explicit literature corrections documented in lines 62–88: (1) `1/2 ≤ κ₀` in `milinovich_ng_stationary_phase_integral` (Lemma 5.2, matching CGG 1998 Lemma 2), (2) corrected `P₂(X) = X^2 - 2(1+γ₀)X + 2(1+γ₀+γ₀^2+3γ₁)` in `mainLeftConj` (`γ₁ = -(deriv riemannZeta₀ 1).re`), and (3) separation of `nonPrincipalErr` weighted by `nonPrincipalExpKernel L N₀ k = e(k N₀ / L) - c_L(k) / φ(L)` when assuming only classical `RH`. Independent residue derivation confirmed every coefficient and sign in `mainRight - mainLeftConj`, matching Gonek's `(T/(4π))(log T)^2` asymptotic (`gonek_first_deriv_moment_asymptotic`).
  - **Differential Test**: `test_a1_5_milinovich_ng` verified `exists_unique_coprime_mul_eq` on `1..40 × 1..40`, exact finite-field character orthogonality for `nonPrincipalExpKernel L N₀ k` across `L = 2..15`, and the algebraic cancellation in `gonek_first_deriv_moment_asymptotic`.

- **`A1-6` — [AsymptoticPillars.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/SteinhausMultiplicative/AsymptoticPillars.lean#L154-L157)**
  - **Declaration**: `harper_steinhaus_first_moment_bounds`.
  - **Audit**: Matches Harper (*Forum Math. Pi* 8, 2020, e1): `∃ c C, 0 < c ∧ c ≤ C ∧ ∀ x ≥ 16, c √x / (log log x)^{1/4} ≤ steinhausIntervalMoment x ≤ C √x / (log log x)^{1/4}`. Threshold `x ≥ 16` ensures `exp(e) < 16`, so `log(log x) > 1 > 0`; corollary `steinhausIntervalMoment_bounds_from_two` clamps via `max 1 (log (log x))` for `x ≥ 2`.
  - **Differential Test**: `test_a1_6_steinhaus` proved `exp(e) < 16` via exact rational Taylor series and verified exact `J = {1, 2}` moment bounds (`1/√2 ≤ 4/π ≤ √2` via `223/71 < π < 22/7`).

- **`A1-7` — [GraphIsomorphismPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Computability/Complexity/GraphIsomorphismPillar.lean#L73-L79)**
  - **Declaration**: `babai_graphIso_quasiPolyTime`.
  - **Helpers**: Audited `encodeFinSimpleGraph` (`n + 1 + n^2` bits, unary vertex count + `False` delimiter + adjacency matrix), `encodeGraphPair` (length `≥ 2`, injective), `graphIsoLanguage`, and `FinTM2` / `ComputableInTime`. `logb 2 L ≥ 1` on all valid encodings, avoiding any `L ∈ {0, 1}` degeneracy.
  - **Differential Test**: `test_a1_7_graph_iso` verified exact bit-string injectivity and `n + 1 + n^2` length across all 12 labeled simple graphs on `n = 0..3`.

---

### Cohort A2 (Formula, Table, and High-Blast Targets)

- **`A2-1` — [OrderClassification.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/Classification/OrderClassification.lean#L62-L64)**
  - **Declaration**: `finite_isSimpleGroup_and_natCard_eq_iff`.
  - **Helpers**: Audited `ExpectedOrder.lean` (`SporadicName.expectedOrder`, `LieTypeIndex.centerOrder`, `LieTypeIndex.chevalleyOrder`, `ValidLieTypeIndex.expectedOrder`, `CFSGIndex.expectedOrder`) and `Classification/Basic.lean` (`n = 0` and `n = 1` boundary theorems proved unconditionally).
  - **Differential Test**: `test_fast_batch.py` verified all 26 sporadic orders against exact ATLAS decimal integers and Lie-type order coincidences/isomorphisms (`A₁(4) ≅ A₁(5)`, `A₁(7) ≅ A₂(2)`, `A₁(9) ≅ A₆`, `A₃(2) ≅ A₈`, `B₂(3) ≅ {}²A₃(2)`, `{}²A₂(3)`, `Sz(8)`, `{}²G₂(27)`, `Tits`, `{}²F₄(2)'`).

- **`A2-2` — [Matveev.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/DiophantineApproximation/Matveev.lean#L819-L830)**
  - **Declaration**: `matveev_reducedDegree_linearForm_log`.
  - **Audit**: Checked `matveevRealityIndex` (`χ ∈ {1, 2}`), `matveevEmbeddingIndex` (`κ ∈ {1, 2}`), `matveevReducedDegree σ = [L:ℚ] / κ ≥ 1`, and `matveevReducedAdditiveConst n χ D = χ⁻¹ (en/2)^χ 30^(n+3) n^3.5 D^2 log(eD)`. Notice when `[L:ℚ]` is odd and `σ(L) ⊄ ℝ` (e.g., `[L:ℚ] = 3`), `D_red = 3/2 ≥ 1`, while `hA` safely uses full `[L:ℚ] * absLogHeight₁ (α i)`. Matches Matveev (2000) Corollary 2.3 and Bugeaud–Mignotte–Siksek (2006) Theorem 9.4 (`realMatveev_linearForm_log` uses `1.4 > e/2`).
  - **Differential Test**: `test_a2_2_matveev` verified `e/2 < 1.4` via rational `exp(1)` bounds, concrete forms over `ℚ` and `D_red = 3/2`, and the `B = 0` sharpness witness `matveev_reducedDegree_sharpness_hB`.

- **`A2-3` — [BurnessGuralnick.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/BurnessGuralnick.lean#L175-L182)**
  - **Declaration**: `burnessGuralnick_primitive_primeOrder_fpr`.
  - **Audit**: Verified against Burness–Guralnick (*Adv. Math.* 411, 2022, Thm 1, Cors 1–3, Table 1) and `FixedPointRatio/Defs.lean` (`IsAltProductAction` with `M ≥ 5, e ≥ 1, 1 ≤ ℓ < M/2`, `IsAltSubsetAction`). Exceptions in `IsBGTableOneOddProductException` match Table 1 (`p=3, |Ω|=28^e, Soc=Sp₆(2)^e, fpr=5/14`; `p=2^f-1, f≥3, |Ω|=(2^f+1)^e, Soc=PSL₂(2^f)^e, fpr=2/(2^f+1)`), and `p=2 ∧ fpr ≤ 4/7` covers all non-alternating involution primitive actions (sharp at `Sp₆(2)` on `28` `O₆⁻(2)` points).
  - **Differential Test**: `test_a2_3_burness_guralnick` verified `M₁₁(11)` (`7920` elements, `fpr = 3/11, 2/11, 1/11, 0`), `AGL₁(p)`, `AGL₃(2)`, `AGL₂(3)`, `PSL₂(8)` (`p=7, fpr=2/9`), `PSL₂(16)` (`p=3,5, fpr=2/17`), exact `Sp₆(2)` actions on all `28` `O₆⁻(2)` (`4/7` transvection, `5/14` order-3) and `36` `O₆⁺(2)` (`4/9` transvection) quadratic forms, and all 3 Lean sharpness witnesses.

- **`A2-4` — [BiluHanrotVoutier.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LehmerSequence/BiluHanrotVoutier.lean#L1155-L1158)**
  - **Declaration**: `biluHanrotVoutier_ge_five`.
  - **Audit**: Verified the 17 sporadic triples `bhvSporadicLehmerTriples` (`k ≥ 13`), the 26 sporadic triples `bhvSporadicLehmerTriplesGeSeven`, and `IsBhvDefectiveLehmer` parametric families (`k ∈ {5, 6, 7, 8, 9, 10, 12}`), plus `BiluHanrotVoutierExt.lean` (23 Lucas triples + `n ∈ {2,3,4}` classifications) and `RealPrimitiveDivisor.lean`.
  - **Differential Test**: `test_fast_batch.py` ran an exhaustive exact `gcd`-stripping search over `1 ≤ a < 160`, `-50 ≤ b < 400`, `5 ≤ k ≤ 30` (`k ≠ 6`), matching Lean's `IsBhvDefectiveLehmer` predicate with **0 mismatches**.

- **`A2-5` — [SymmetricPlanePartition.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SymmetricFunction/BoxPartition/SymmetricPlanePartition.lean#L353-L357)**
  - **Declaration**: `koutschanKauersZeilberger_qTSPP`.
  - **Helpers**: Added `PaperLib/RingTheory/HabiroRing` to sparse checkout (`git sparse-checkout add`) and audited `QAnalogue.lean` (`qInt`, `polyQInt`, `qBinom`), plus `BoxPartition/Basic.lean` (`IsTotallySymmetric`, `orbitCount`). Denominator-cleared formulation in `ℤ[X]` matches Koutschan–Kauers–Zeilberger (2011).
  - **Differential Test**: `test_fast_batch.py` checked the exact `ℤ[X]` polynomial identity for `n = 0, 1, 2, 3, 4` (`T₃(0..4) = 1, 2, 5, 16, 66`, degrees `0, 1, 10, 40, 110`).

- **`A2-6` — [GuralnickMaroti.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean#L51-L55)**
  - **Declaration**: `Group.guralnick_maroti_commutator_bound`.
  - **Audit**: Matches Guralnick–Maróti (*Adv. Math.* 226, 2011, Thm 1.8): `Finite [G,G] ∧ |[G,G]| < n^((7 + log₂ n)/2)` for `1 < n`, deduced Neumann–Vaughan-Lee (`n^((3 + 5 log₂ n)/2)`) and unconditional `n = 2` base (`DihedralGroup 4`) and `n = 1` sharpness (`ZMod 3`).
  - **Differential Test**: `test_a2_6_guralnick_maroti` verified exact integer/power inequalities (zero floats) on `D_{2m}` (`m = 3..25`), Heisenberg groups mod `p ∈ {2,3,5}`, class-2 2-groups with Wiegold-extremal growth `2^(d(d-1)/2)` (`d = 2..11`), `A₄`, `S₄`, `A₅`, and `S₅`.

- **`A2-7` — [AckermanCrossing.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean#L182-L192)**
  - **Declarations**: `pach_radoicic_tardos_toth_linear_crossing_le` (`3 ≤ |V| → 24|E| ≤ 6cr(G) + 103(|V| - 2)`) and `IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le` (`G.IsKPlanar 4 → 4 ≤ |V| → |E| + 12 ≤ 6|V|`).
  - **Helpers**: Audited `KPlanarDrawing.lean` (`IsKPlanarDrawing`, `IsKPlanar`, Bernoulli sampling) and `CrossingNumber.lean` (`IsGoodDrawing`, `IsSimpleDrawing`). Arithmetic `(4·5³)/(27·(139/6)²) = 2000/57963 > 1/29` and density threshold `139/20 = 695/100` in the Crossing Lemma corollaries are exact.
  - **Differential Test**: `test_a2_7_ackerman` verified Crossing Lemma bounds against Guy/Zarankiewicz crossing numbers on `K_n` (`n = 3..30`) and `K_{m,n}` (`m,n = 3..17`), plus `K₂` (`|V|=2`) and `K₅` (`6.95 |V|`) sharpness witnesses.

- **`A2-8` — [AgostonPalvolgyi.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SimpleGraph/UnitDistance/AgostonPalvolgyi.lean#L680-L682)**
  - **Declaration**: `four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) : 4 * |E(G)|^3 ≤ 29 * |V|^4`.
  - **Helpers**: Audited `ConvexDegreeBound.lean` (`agostonPalvolgyi_convex_degree_bound` proved unconditionally for `|V| ≥ 3`) and `SmallUnitDistance/Basic.lean` (`IsUnitDistRealizable` allows weak unit-distance subgraphs, preserving the upper bound). Constant `(29/4)^(1/3) ≈ 1.9354` matches Ágoston–Pálvölgyi (*Studia Sci. Math. Hungar.*, 2022, Thm 1).
  - **Differential Test**: `test_a2_8_agoston_palvolgyi` verified both `4|E|³ ≤ 29|V|⁴` and `agostonPalvolgyi_convex_degree_bound` on exact planar maxima `u(0..14)`, Moser spindle `(7, 11)`, hypercubes `Q₂, Q₃, Q₄`, and the `ℝ⁴` Lenz `K_{30,30}` (`(60, 900)`) violation.

---

## Differential Test Run Summary

- `python3 formal-papers-audit/play_a/oracle/test_fast_batch.py` — **exit code 0** (`A2-1` 26 sporadics + Lie-type spot checks, `A2-4` BHV search `0` mismatches, `A2-5` `q`-TSPP `n=0..4`).
- `python3 formal-papers-audit/play_a/oracle/test_remaining_batch.py` — **exit code 0** (`A2-2`, `A2-3`, `A2-6`, `A2-7`, `A2-8`, `A1-2`, `A1-4`, `A1-5`, `A1-6`, `A1-7` — `ALL REMAINING EXACT DIFFERENTIAL TESTS PASSED (0 FAILURES).`).
