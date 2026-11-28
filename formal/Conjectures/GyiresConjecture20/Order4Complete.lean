import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Conjectures.GyiresConjecture20.Order4Analytic
import Conjectures.GyiresConjecture20.Order4Outer
import Conjectures.GyiresConjecture20.Order4TreeTop

/-!
# Complete Exact Resolution of Gyires's Conjecture 20 at Order `n = 4`

This module combines:
- The uniform equality case `A = J_mat 4` (`‖A - J_4‖_F^2 = 0`),
- The analytic ball `0 < ‖A - J_4‖_F^2 ≤ 1/4` (`Order4.order4_ball_strict`), and
- The kernel-checked Q20 outer-region certificate `‖A - J_4‖_F^2 ≥ 1/4`
  (`Order4.rootCertTree_ok` + `Order4.checkTree_sound`, pure kernel `decide`)

to prove unconditionally for EVERY `4 × 4` doubly stochastic matrix `A ∈ Ω_4`:
1. **`gyires_single_term_order4`:** `3 * (A * Aᵀ).permanent ≤ 32 * A.permanent ^ 2`
   with equality if and only if `A = J_mat 4`.
2. **`gyires_conjecture20_order4`:**
   `3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤ 128 * A.permanent ^ 2`
   with equality if and only if `A = J_mat 4`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-- **Outer-Region Strict Theorem (`s ≥ 1/4`):**
For every `A ∈ Ω_4` with `‖A - J_4‖_F^2 ≥ 1/4`, `3 * per(A * Aᵀ) < 32 * per(A)^2`. -/
theorem order4_outer_strict {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hs : 1 / 4 ≤ frobNormSq (A - J_mat 4)) :
    3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2 := by
  obtain ⟨A', hF, hper, hperAAT⟩ := Order4.exists_feasibleIn_rootBox hA hs
  have hlt := Order4.checkTree_sound Order4.rootCertTree Order4.rootBox A' Order4.rootCertTree_ok hF
  rwa [hper, hperAAT] at hlt

/-- **Strict Single-Term Inequality for `A ≠ J_mat 4` at `n = 4`.** -/
theorem order4_single_term_strict {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hne : A ≠ J_mat 4) :
    3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2 := by
  have hpos : 0 < frobNormSq (A - J_mat 4) := by
    have hnn := frobNormSq_nonneg (A - J_mat 4)
    have hne0 : frobNormSq (A - J_mat 4) ≠ 0 := by
      intro h0
      exact hne ((frobNormSq_sub_J_mat_eq_zero_iff A).mp h0)
    exact lt_of_le_of_ne hnn (Ne.symm hne0)
  rcases le_or_gt (frobNormSq (A - J_mat 4)) (1 / 4) with hle | hgt
  · exact Order4.order4_ball_strict hA hpos hle
  · exact order4_outer_strict hA hgt.le

/-- **Theorem T1 (Stronger Single-Term Gyires Inequality at Order `n = 4`):**
For EVERY `4 × 4` doubly stochastic matrix `A ∈ Ω_4`,
`3 * (A * Aᵀ).permanent ≤ 32 * A.permanent ^ 2`, with equality if and only if `A = J_mat 4`. -/
theorem gyires_single_term_order4 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDoublyStochastic A) :
    3 * (A * Aᵀ).permanent ≤ 32 * A.permanent ^ 2 ∧
    (3 * (A * Aᵀ).permanent = 32 * A.permanent ^ 2 ↔ A = J_mat 4) := by
  have hJ_eq : 3 * (J_mat 4 * (J_mat 4)ᵀ).permanent = 32 * (J_mat 4).permanent ^ 2 := by
    have h := gyiresSingleTerm_J_mat_eq (n := 4) (by norm_num)
    rw [d_n_four] at h
    linarith
  by_cases hJ : A = J_mat 4
  · subst hJ
    exact ⟨le_of_eq hJ_eq, ⟨fun _ => rfl, fun _ => hJ_eq⟩⟩
  · have hlt := order4_single_term_strict hA hJ
    exact ⟨hlt.le, ⟨fun heq => False.elim (hlt.ne heq), fun heq => False.elim (hJ heq)⟩⟩

/-- **Corollary C1 (Complete Resolution of Gyires's Conjecture 20 at Order `n = 4`):**
For EVERY `4 × 4` doubly stochastic matrix `A ∈ Ω_4`,
`3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤ 128 * A.permanent ^ 2`,
with equality if and only if `A = J_mat 4`. -/
theorem gyires_conjecture20_order4 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDoublyStochastic A) :
    3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤
      128 * A.permanent ^ 2 ∧
    (3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) =
      128 * A.permanent ^ 2 ↔ A = J_mat 4) := by
  have h1 := gyires_single_term_order4 A hA
  have h2 := gyires_single_term_order4 Aᵀ hA.transpose
  have hS1 : gyiresSingleTerm A := (gyiresSingleTerm_four_iff A).mpr h1.1
  have hS2 : gyiresSingleTerm Aᵀ := (gyiresSingleTerm_four_iff Aᵀ).mpr h2.1
  have heq_d : d_n 4 * (A * Aᵀ).permanent = A.permanent ^ 2 ↔ A = J_mat 4 := by
    rw [d_n_four]
    constructor
    · intro h; exact h1.2.mp (by linarith)
    · intro h; have := h1.2.mpr h; linarith
  have hC := gyiresConj20_with_eq_of_singleTerm (by norm_num : 0 < 4) hS1 hS2 heq_d
  refine ⟨(gyiresConj20_four_iff A).mp hC.1, ?_⟩
  rw [← hC.2, d_n_four]
  constructor <;> intro h <;> linarith

end GyiresConjecture20
