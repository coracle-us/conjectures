/-
Copyright 2026 Jon McBee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Conjectures.MincProblem8.Order4TreeTop
import Conjectures.MincProblem8.LocalNeighborhoods
import Conjectures.MincProblem8.FlagReduction
import Conjectures.MincProblem8.Quantitative

/-!
# Complete Formal Proof of Minc Problem 8 on `Ω_4`

Combines:
1. The radial Bernstein–Walsh–Hadamard reduction (`FlagReduction`, `Quantitative`,
   `WalshBernstein`), reducing strict monotonicity of `f_A(θ) = per((1 - θ) J_4 + θ A)` on
   `[0, 1]` and its full equality locus to the endpoint inequality `0 ≤ bernA2 A` (with equality
   iff `A = J_4` or `IsFourCycleMidpoint A`).
2. The `J_4` local ball `0 < s ≤ 1 / 5` (`j4_ball_bernA2_pos` in `LocalNeighborhoods`).
3. The `4`-cycle local ball `in4CycleBallReal A` (`fourCycle_ball_bernA2_pos` in
   `LocalNeighborhoods`).
4. The pure-kernel Q20 interval branch-and-bound certificate covering the remaining outer domain
   (`order4_outer_certified` in `Order4TreeTop`, checked via `decide`).
-/

open scoped Matrix BigOperators
open Matrix

namespace MincProblem8

open GyiresConjecture20
open GyiresConjecture20.Order4

private lemma walshZ_submatrix_liftPerm3_id (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    walshZ (A.submatrix (liftPerm3 σ) id) i j = walshZ A (σ i) (σ j) := by
  have hY : walshY (A.submatrix (liftPerm3 σ) id) = (walshY A).submatrix σ id :=
    walshBlock_submatrix_liftPerm3 A σ
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, hY, Matrix.submatrix_apply, id_eq]

private lemma perm_sort_data {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (τ : Equiv.Perm (Fin 3))
    (h21 : walshZ A (τ 2) (τ 2) ≤ walshZ A (τ 1) (τ 1))
    (h10 : walshZ A (τ 1) (τ 1) ≤ walshZ A (τ 0) (τ 0)) :
    ∃ σ : Equiv.Perm (Fin 4),
      IsDoublyStochastic (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) ∧
      walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 2 2 ≤
        walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 1 1 ∧
      walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 1 1 ≤
        walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 0 0 ∧
      walshS (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) = walshS A ∧
      bernA2 (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) = bernA2 A ∧
      (IsFourCycleMidpoint (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) ↔ IsFourCycleMidpoint A) ∧
      (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4)) = J_mat 4 ↔ A = J_mat 4) := by
  let σ : Equiv.Perm (Fin 4) := liftPerm3 τ
  refine ⟨σ, hA.submatrix_perm σ 1, ?_, ?_, walshS_submatrix_perm hA σ 1,
    bernA2_submatrix_perm hA σ 1, isFourCycleMidpoint_submatrix_iff A σ 1, ?_⟩
  · change walshZ (A.submatrix (liftPerm3 τ) id) 2 2 ≤ walshZ (A.submatrix (liftPerm3 τ) id) 1 1
    rw [walshZ_submatrix_liftPerm3_id, walshZ_submatrix_liftPerm3_id]
    exact h21
  · change walshZ (A.submatrix (liftPerm3 τ) id) 1 1 ≤ walshZ (A.submatrix (liftPerm3 τ) id) 0 0
    rw [walshZ_submatrix_liftPerm3_id, walshZ_submatrix_liftPerm3_id]
    exact h10
  · constructor
    · intro h
      ext i j
      have h' := congr_fun (congr_fun h (σ⁻¹ i)) j
      simpa [J_mat_apply] using h'
    · intro h
      ext i j
      simp [h, J_mat_apply]

private lemma exists_rowPerm_sorted {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ∃ σ : Equiv.Perm (Fin 4),
      IsDoublyStochastic (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) ∧
      walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 2 2 ≤
        walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 1 1 ∧
      walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 1 1 ≤
        walshZ (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) 0 0 ∧
      walshS (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) = walshS A ∧
      bernA2 (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) = bernA2 A ∧
      (IsFourCycleMidpoint (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))) ↔ IsFourCycleMidpoint A) ∧
      (A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4)) = J_mat 4 ↔ A = J_mat 4) := by
  rcases le_total (walshZ A 1 1) (walshZ A 0 0) with h01 | h10 <;>
    rcases le_total (walshZ A 2 2) (walshZ A 1 1) with h12 | h21 <;>
    rcases le_total (walshZ A 2 2) (walshZ A 0 0) with h02 | h20
  · exact perm_sort_data hA 1 h12 h01
  · exact perm_sort_data hA 1 h12 h01
  · exact perm_sort_data hA (Equiv.swap 1 2)
      (by simpa [Equiv.swap_apply_def] using h21)
      (by simpa [Equiv.swap_apply_def] using h02)
  · exact perm_sort_data hA (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2)
      (by
        have ha : ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2) = 1 := by decide
        have hb : ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1) = 0 := by decide
        rw [ha, hb]; exact h01)
      (by
        have hb : ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1) = 0 := by decide
        have hc : ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) = 2 := by decide
        rw [hb, hc]; exact h20)
  · exact perm_sort_data hA (Equiv.swap 0 1)
      (by simpa [Equiv.swap_apply_def] using h02)
      (by simpa [Equiv.swap_apply_def] using h10)
  · exact perm_sort_data hA (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
      (by
        have ha : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2) = 0 := by decide
        have hb : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1) = 2 := by decide
        rw [ha, hb]; exact h20)
      (by
        have hb : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1) = 2 := by decide
        have hc : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) = 1 := by decide
        rw [hb, hc]; exact h12)
  · exact perm_sort_data hA (Equiv.swap 0 2)
      (by simpa [Equiv.swap_apply_def] using h10)
      (by simpa [Equiv.swap_apply_def] using h21)
  · exact perm_sort_data hA (Equiv.swap 0 2)
      (by simpa [Equiv.swap_apply_def] using h10)
      (by simpa [Equiv.swap_apply_def] using h21)

private lemma bernA2_J_mat : bernA2 (J_mat 4) = 0 := by
  have h1 := mincP8Deriv_at_one (J_mat 4)
  have h0 : mincP8Deriv (J_mat 4) 1 = 0 := by simp [mincP8Deriv]
  linarith

/-- Nonnegativity and full equality characterization of the endpoint Bernstein coefficient
`bernA2 A = f'_A(1)` on `Ω_4`. -/
theorem order4_bernA2_nonneg_iff {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    0 ≤ bernA2 A ∧ (bernA2 A = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A) := by
  obtain ⟨σ, hB, h21, h10, _, hBB, hFC, hJ⟩ := exists_rowPerm_sorted hA
  let B := A.submatrix σ ⇑(1 : Equiv.Perm (Fin 4))
  change IsDoublyStochastic B at hB
  change walshZ B 2 2 ≤ walshZ B 1 1 at h21
  change walshZ B 1 1 ≤ walshZ B 0 0 at h10
  change bernA2 B = bernA2 A at hBB
  change IsFourCycleMidpoint B ↔ IsFourCycleMidpoint A at hFC
  change B = J_mat 4 ↔ A = J_mat 4 at hJ
  suffices h : 0 ≤ bernA2 B ∧ (bernA2 B = 0 ↔ B = J_mat 4 ∨ IsFourCycleMidpoint B) by
    rw [hBB, hFC, hJ] at h
    exact h
  by_cases hBJ : B = J_mat 4
  · rw [hBJ, bernA2_J_mat]
    simp
  · have hs_pos : 0 < walshS B :=
      lt_of_le_of_ne (walshS_nonneg B) (Ne.symm ((walshS_eq_zero_iff hB).not.mpr hBJ))
    have of_pos : 0 < bernA2 B →
        0 ≤ bernA2 B ∧ (bernA2 B = 0 ↔ B = J_mat 4 ∨ IsFourCycleMidpoint B) := by
      intro hpos
      refine ⟨hpos.le, ⟨fun hz => by linarith, fun hor => ?_⟩⟩
      rcases hor with h | hfc
      · exact (hBJ h).elim
      · have hz := bernA2_eq_zero_of_fourCycleMidpoint hfc
        linarith
    by_cases hs_le : walshS B ≤ 1 / 5
    · exact of_pos (j4_ball_bernA2_pos hB hs_pos hs_le)
    · push Not at hs_le
      by_cases hn4 : in4CycleBallReal B
      · obtain ⟨hge, hiff⟩ := fourCycle_ball_bernA2_pos hB h21 h10
          hn4.1 hn4.2.1 hn4.2.2.1 hn4.2.2.2
        refine ⟨hge, ⟨fun hz => Or.inr (hiff.mp hz), fun hor => ?_⟩⟩
        rcases hor with h | hfc
        · exact (hBJ h).elim
        · exact hiff.mpr hfc
      · exact of_pos (order4_outer_certified hB h21 h10 hs_le hn4)

/-- Endpoint permanent–subpermanent inequality on `Ω_4`: `16 * per(B) ≥ σ_3(B)`,
with equality iff `B = J_4` or `B` is a `4`-cycle midpoint. -/
theorem mincP8_order4_endpoint {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : IsDoublyStochastic B) :
    0 ≤ 16 * B.permanent - sigma3 B ∧
      (16 * B.permanent - sigma3 B = 0 ↔ B = J_mat 4 ∨ IsFourCycleMidpoint B) := by
  obtain ⟨hge, hiff⟩ := order4_bernA2_nonneg_iff hB
  have hrel : 16 * B.permanent - sigma3 B = 4 * bernA2 B := by
    unfold bernA2
    ring
  rw [hrel]
  constructor
  · linarith
  · constructor <;> intro h
    · exact hiff.mp (by linarith)
    · have hz := hiff.mpr h
      linarith

/-- Complete solution of Minc Problem 8 on `Ω_4`:
for every `4 × 4` doubly stochastic matrix `A`, `f_A(θ) = per((1 - θ) J_4 + θ A)`
is nondecreasing on `[0, 1]`, strictly increasing on `[0, 1]` iff `A ≠ J_4`,
with `f'_A(θ) > 0` for all `θ ∈ (0, 1)` when `A ≠ J_4`, and
`f'_A(1) = 0 ↔ A = J_4 ∨ IsFourCycleMidpoint A`. -/
theorem mincP8_order4_strict_increasing {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (mincP8Poly A) t) ∧
    MonotoneOn (mincP8Poly A) (Set.Icc 0 1) ∧
    (A ≠ J_mat 4 → ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (mincP8Poly A) t) ∧
    (StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) ↔ A ≠ J_mat 4) ∧
    (deriv (mincP8Poly A) 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A) :=
  flag_order4_of_endpoint (fun _ hB => mincP8_order4_endpoint hB) hA

/-- Explicit quantitative derivative lower bound on `[0, 1]` for all `A ∈ Ω_4`. -/
theorem mincP8_order4_deriv_gap {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * (1 - t) * (3 + t) * frobNormSq (A - J_mat 4) / 24 ≤
      deriv (mincP8Poly A) t :=
  flag_deriv_bound_of_endpoint hA (mincP8_order4_endpoint hA).1 ht

end MincProblem8
