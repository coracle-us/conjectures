import Conjectures.GeometricLatticeHPoly.Defs
import Conjectures.GeometricLatticeHPoly.LowRankBarriers
import Conjectures.GeometricLatticeHPoly.Rank4LogConcavity
import Conjectures.GeometricLatticeHPoly.Absorption
import Conjectures.GeometricLatticeHPoly.GabidulinHPoly
import Conjectures.GeometricLatticeHPoly.MatroidExistence
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Main Entrypoint: Geometric-Lattice Order-Complex `h`-Polynomial Unimodality Disproof & Structural Theorems

This file re-exports the complete, zero-`sorry`, zero-`native_decide` formalization of all four
main theorems of *"Non-Unimodal Order-Complex `h`-Polynomials of Geometric Lattices"* over
genuine Mathlib `Matroid` definitions:

* **Theorem A (Disproof of Unimodality of `h_L(t)` for EVERY rank `r ≥ 10`):**
  - `disproof_geometricLattice_hPoly_unimodal`: explicit rank-10 counterexample `𝒜_{10,27}`
    (`affineGabidulinMatroid 10 3 3`), a genuine finite simple Mathlib `Matroid` with
    `¬ IsUnimodal (hPoly M)`.
  - `theorem_A_rank10_exact_window`: complete global classification at rank `10` for EVERY prime
    power `q = p^e`: `IsUnimodal (hPoly 𝒜_{10, p^e}) ↔ p^e ∉ {27, 29, ..., 73}` (exact 16 prime
    powers; strict valley `h_6 < h_7 > h_8 < h_9` inside; strict monotonicity for all `q ≥ 75`).
  - `theorem_A_all_rank_ge_11_matroid` & `disproof_geometricLattice_hPoly_unimodal_every_rank_ge_10`:
    for EVERY rank `r ≥ 10`, there exists a genuine finite simple Mathlib `Matroid` of rank `r`
    whose order-complex `h`-polynomial `hPoly M` is NOT unimodal (using Euclid's infinitude of
    primes for `r ≥ 11` and `𝒜_{10,27}` for `r = 10`).
* **Theorem B (Universal Low-Rank Chain-Polynomial Unimodality):**
  - `theorem_B_low_rank_unimodality`: for every finite matroid `M`, `properChainPoly M` is unimodal
    for `1 ≤ rank M ≤ 6` and `fullChainPoly M` is unimodal for `1 ≤ rank M ≤ 8`.
* **Theorem C (Rank-4 Strict Log-Concavity & Basterfield–Kelly / Greene Inequality):**
  - `theorem_C_basterfield_kelly_greene`: unconditional `W_1(M) ≤ W_{r-1}(M)` for every simple
    finite matroid of rank `r ≥ 2`.
  - `theorem_C_rank4_melchior` & `theorem_C_rank4_const_line_size`: strict log-concavity of both
    `properChainPoly M` and `fullChainPoly M` at rank `4` under Melchior's inequality or constant
    line size.
* **Theorem D (Whittle `q`-Lift Multichain Zeta Identity & Direct-Sum Multiplicativity):**
  - `theorem_D_whittle_qlift`: `Z_{L_q(M)}(m) = ∑_{j=0}^m S_M(m, j; q)` and
    `S_{M₁ ⊕ M₂}(m, j; q) = S_{M₁}(m, j; q) * S_{M₂}(m, j; q)`.
-/

open Polynomial

namespace GeometricLatticeHPoly

/-! ### Theorem A: Disproof of Order-Complex `h`-Polynomial Unimodality -/

/-- **Theorem A (Global Rank-10 Classification for `𝒜_{10, p^e}`):**
For EVERY prime `p` and `e ≥ 1`, let `M = affineGabidulinMatroid 10 p e` (a genuine finite simple
rank-10 Mathlib `Matroid`). Then `hPoly M` is unimodal if and only if `p ^ e` is NOT among the
exact 16 prime powers `{27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73}`.
Inside that window, `hPoly M` has the strict valley `h_6 < h_7 > h_8 < h_9`; for all `p^e ≥ 75`,
`hPoly M` is strictly increasing `h_0 < h_1 < ... < h_9`. -/
theorem theorem_A_rank10_exact_window (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) :
    let M := affineGabidulinMatroid 10 p e (by omega) he
    (IsUnimodal (hPoly M) ↔ p ^ e ∉ rank10PrimePowerWindow) ∧
    (p ^ e ∈ rank10PrimePowerWindow →
      (hPoly M).coeff 6 < (hPoly M).coeff 7 ∧
      (hPoly M).coeff 8 < (hPoly M).coeff 7 ∧
      (hPoly M).coeff 8 < (hPoly M).coeff 9) ∧
    (75 ≤ p ^ e → ∀ j < 9, (hPoly M).coeff j < (hPoly M).coeff (j + 1)) := by
  intro M
  have hp : Nat.Prime p := Fact.out
  have hq2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hglob := rank10_A_global (p ^ e) hq2
  have hwin := rank10_primePower_iff (p ^ e) ⟨p, e, hp, he, rfl⟩
  have hdeg : (hPoly M).natDegree = 9 :=
    affineGabidulinMatroid_hPoly_natDegree 10 p e (by omega) he (evalA_h_10_top_pos (p ^ e) hq2).ne'
  have hcoeff : ∀ j ≤ 9, (hPoly M).coeff j = evalA_h 10 (p ^ e) j := fun j hj =>
    affineGabidulinMatroid_hPoly_coeff 10 p e (by omega) he (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnimodal
    rw [hdeg]
    have hseq_iff : IsUnimodalSeq (fun k => (hPoly M).coeff k) 9 ↔ IsUnimodalSeq (evalA_h 10 (p ^ e)) 9 := by
      constructor <;> (rintro ⟨m, hm9, hinc, hdec⟩; refine ⟨m, hm9, fun i j hij hjm => ?_, fun i j hmi hij hj9 => ?_⟩)
      · rw [← hcoeff i (by omega), ← hcoeff j (by omega)]; exact hinc i j hij hjm
      · rw [← hcoeff i (by omega), ← hcoeff j (by omega)]; exact hdec i j hmi hij hj9
      · dsimp only; rw [hcoeff i (by omega), hcoeff j (by omega)]; exact hinc i j hij hjm
      · dsimp only; rw [hcoeff i (by omega), hcoeff j (by omega)]; exact hdec i j hmi hij hj9
    rw [hseq_iff, hglob.2.2, hwin]
  · intro hmem
    obtain ⟨h67, h87, h89⟩ := hglob.1 (hwin.2 hmem)
    rw [hcoeff 6 (by omega), hcoeff 7 (by omega), hcoeff 8 (by omega), hcoeff 9 (by omega)]
    exact ⟨h67, h87, h89⟩
  · intro h75 j hj
    rw [hcoeff j (by omega), hcoeff (j + 1) (by omega)]
    exact hglob.2.1 h75 j hj

/-- **Headline Disproof (Explicit Rank-10 Counterexample `𝒜_{10,27}`):**
There exists a finite simple Mathlib `Matroid` `M` of rank `10` (explicitly `𝒜_{10,27}`) whose
order-complex `h`-polynomial `hPoly M` is NOT unimodal! -/
theorem disproof_geometricLattice_hPoly_unimodal :
    ∃ (α : Type) (_ : Fintype α) (M : Matroid α),
      M.Finite ∧ IsSimple M ∧ rank M = 10 ∧ ¬ IsUnimodal (hPoly M) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := affineGabidulinMatroid 10 3 3 (by omega) (by omega)
  have hwin : (3 ^ 3 : ℕ) ∈ rank10PrimePowerWindow := by decide
  refine ⟨_, Fintype.ofFinite _, M, inferInstance,
    affineGabidulinMatroid_isSimple 10 3 3 (by omega) (by omega),
    affineGabidulinMatroid_rank 10 3 3 (by omega) (by omega), ?_⟩
  intro huni
  exact ((theorem_A_rank10_exact_window 3 3 (by omega)).1.1 huni) hwin

/-- **Theorem A (All-Rank `r ≥ 11` Unconditional Matroid Disproof):**
For EVERY rank `r ≥ 11`, there exists `Q₀` such that for EVERY prime `p` and `e ≥ 1` with
`Q₀ ≤ p ^ e`, the genuine finite simple rank-`r` Mathlib matroid `𝒜_{r, p^e}` has strict valley
`h_{r-4} < h_{r-3} > h_{r-2} < h_{r-1}` and is NOT unimodal! -/
theorem theorem_A_all_rank_ge_11_matroid {r : ℕ} (hr : 11 ≤ r) :
    ∃ Q₀ : ℕ, ∀ (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e), Q₀ ≤ p ^ e →
      let M := affineGabidulinMatroid r p e (by omega) he
      M.Finite ∧ IsSimple M ∧ rank M = r ∧
      (hPoly M).coeff (r - 4) < (hPoly M).coeff (r - 3) ∧
      (hPoly M).coeff (r - 2) < (hPoly M).coeff (r - 3) ∧
      (hPoly M).coeff (r - 2) < (hPoly M).coeff (r - 1) ∧
      ¬ IsUnimodal (hPoly M) := by
  obtain ⟨Q₀, hQ₀⟩ := evalA_h_not_unimodal_eventually hr
  refine ⟨Q₀, fun p e _ he hq => ?_⟩
  intro M
  obtain ⟨h1, h2, h3, htop, _⟩ := hQ₀ (p ^ e) hq
  have hcoeff : ∀ j < r, (hPoly M).coeff j = evalA_h r (p ^ e) j := fun j hj =>
    affineGabidulinMatroid_hPoly_coeff r p e (by omega) he hj
  have hdeg : (hPoly M).natDegree = r - 1 :=
    affineGabidulinMatroid_hPoly_natDegree r p e (by omega) he htop.ne'
  refine ⟨inferInstance,
    affineGabidulinMatroid_isSimple r p e (by omega) he,
    affineGabidulinMatroid_rank r p e (by omega) he,
    by rw [hcoeff (r - 4) (by omega), hcoeff (r - 3) (by omega)]; exact h1,
    by rw [hcoeff (r - 2) (by omega), hcoeff (r - 3) (by omega)]; exact h2,
    by rw [hcoeff (r - 2) (by omega), hcoeff (r - 1) (by omega)]; exact h3, ?_⟩
  exact not_isUnimodal_of_valley (i := r - 3) (j := r - 2) (k := r - 1)
    (by omega) (by omega) (by rw [hdeg])
    (by rw [hcoeff (r - 2) (by omega), hcoeff (r - 3) (by omega)]; exact h2)
    (by rw [hcoeff (r - 2) (by omega), hcoeff (r - 1) (by omega)]; exact h3)

/-- **Universal Disproof Across EVERY Rank `r ≥ 10`:**
For EVERY integer `r ≥ 10`, there exists a finite simple Mathlib `Matroid` of exact rank `r`
whose order-complex `h`-polynomial `hPoly M` is NOT unimodal! -/
theorem disproof_geometricLattice_hPoly_unimodal_every_rank_ge_10 {r : ℕ} (hr : 10 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (M : Matroid α),
      M.Finite ∧ IsSimple M ∧ rank M = r ∧ ¬ IsUnimodal (hPoly M) := by
  by_cases hr10 : r = 10
  · subst hr10; exact disproof_geometricLattice_hPoly_unimodal
  · obtain ⟨Q₀, hQ₀⟩ := theorem_A_all_rank_ge_11_matroid (r := r) (by omega)
    obtain ⟨p, hpQ, hp⟩ := Nat.exists_infinite_primes Q₀
    have : Fact p.Prime := ⟨hp⟩
    have h := hQ₀ p 1 (by omega) (by simpa using hpQ)
    exact ⟨_, Fintype.ofFinite _, affineGabidulinMatroid r p 1 (by omega) (by omega),
      h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

/-- **Theorem A (Projective Family `𝒢_{r,q}` Summary):**
Global rank-10 window `[27..74]` (16 prime powers) + all-rank `r ≥ 11` asymptotic disproof. -/
theorem theorem_A_projective_G :
    (∀ q, 2 ≤ q → (IsUnimodalSeq (evalG_h 10 q) 9 ↔ ¬ (27 ≤ q ∧ q ≤ 74))) ∧
    (∀ r, 11 ≤ r → ∃ Q₀, ∀ q, Q₀ ≤ q → ¬ IsUnimodalSeq (evalG_h r q) (r - 1)) :=
  ⟨fun q hq => (rank10_G_global q hq).2.2,
   fun _ hr => let ⟨Q₀, hQ₀⟩ := evalG_h_not_unimodal_eventually hr; ⟨Q₀, fun q hq => (hQ₀ q hq).2.2.2.2⟩⟩

/-! ### Theorem B: Universal Low-Rank Chain-Polynomial Unimodality -/

theorem theorem_B_low_rank_unimodality {α : Type*} (M : Matroid α) [M.Finite] :
    (∀ k, (k + 1) * properChainCount M (k + 1) ≥ 2 * (rank M - 1 - k) * properChainCount M k) ∧
    (1 ≤ rank M → rank M ≤ 6 → IsUnimodal (properChainPoly M)) ∧
    (1 ≤ rank M → rank M ≤ 8 → IsUnimodal (fullChainPoly M)) :=
  ⟨fun k => chain_double_counting M k,
   fun h1 h6 => properChainPoly_isUnimodal_of_rank_le_six M h1 h6,
   fun h1 h8 => fullChainPoly_isUnimodal_of_rank_le_eight M h1 h8⟩

/-! ### Theorem C: Basterfield–Kelly / Greene & Rank-4 Strict Log-Concavity -/

theorem theorem_C_basterfield_kelly_greene {α : Type*} (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : 2 ≤ rank M) :
    whitney M 1 ≤ whitney M (rank M - 1) :=
  whitney_one_le_whitney_coatom M hsimp hr

theorem theorem_C_rank4_melchior {α : Type*} (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : rank M = 4)
    (hMelchior : ∀ H : FlatOfRank M 3, planePointLineFlags M H + 3 ≤ 3 * planeLines M H) :
    IsStrictLogConcave (properChainPoly M) ∧ IsStrictLogConcave (fullChainPoly M) :=
  let h := rank4_strictLogConcave_of_melchior M hsimp hr hMelchior
  ⟨h.2.2.1, h.2.2.2⟩

theorem theorem_C_rank4_const_line_size {α : Type*} (M : Matroid α) [M.Finite]
    (hsimp : IsSimple M) (hr : rank M = 4)
    {a : ℕ} (ha : 2 ≤ a) (hconst : ∀ L : FlatOfRank M 2, L.1.1.ncard = a) :
    IsStrictLogConcave (properChainPoly M) ∧ IsStrictLogConcave (fullChainPoly M) :=
  let h := rank4_strictLogConcave_of_const_line_size M hsimp hr ha hconst
  ⟨h.2.2.1, h.2.2.2⟩

/-! ### Theorem D: Whittle `q`-Lift Multichain Zeta Identity & Direct-Sum Multiplicativity -/

theorem theorem_D_whittle_qlift {F E V : Type*} [Field F] [Fintype F] [Finite E]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (v : E → V) (m : ℕ) :
    fullMultichainCount (whittleQLift (F := F) v) m =
      ∑ j ∈ Finset.range (m + 1), whittleS (linearMatroid (F := F) v) m j (Fintype.card F) :=
  whittleQLift_fullMultichainCount v m

theorem theorem_D_whittle_directSum {F E₁ E₂ V₁ V₂ : Type*} [Field F]
    [Finite E₁] [Finite E₂]
    [AddCommGroup V₁] [Module F V₁] [Module.Finite F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₂]
    (v₁ : E₁ → V₁) (v₂ : E₂ → V₂) (m j q : ℕ) :
    let v₁₂ : E₁ ⊕ E₂ → V₁ × V₂ := Sum.elim (fun e => (v₁ e, 0)) (fun e => (0, v₂ e))
    whittleS (linearMatroid (F := F) v₁₂) m j q =
      whittleS (linearMatroid (F := F) v₁) m j q * whittleS (linearMatroid (F := F) v₂) m j q :=
  whittleS_directSum v₁ v₂ m j q

end GeometricLatticeHPoly
