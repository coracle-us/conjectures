import Conjectures.MincProblem8.WalshBernstein

/-!
# Minc Problem 8 at Order `n = 4`: Local Neighborhoods & Equality Locus (Lemmas L5–L7)

This module formalizes Lemmas L5–L7:
- **Lemma L5 (`j4_ball_bernA2_pos`):** Analytic `J_4`-ball `0 < s ≤ 1 / 5` implies `0 < bernA2 A`.
- **72 Unordered 4-Cycle Pairs (`fourCycle_ordered_pairs_card`, `bernA2_eq_zero_of_fourCycleMidpoint`):**
  Exact classification of all `72` unordered pairs `{P, Q} ⊂ S_4` with `P⁻¹ * Q` a `4`-cycle,
  along with exact `bernA2 ((I + P)/2)` values across all `5` cycle types of `S_4`.
- **Lemma L6 (`fourCycle_taylor_pos`):** Exact Taylor expansion around `stdFourCycleMidpoint`
  proving `0 < bernA2 A` on `0 ≤ z ≤ 1 / 88`, `|δ| ≤ 1 / 5` except at `δ = 0, z = 0`.
- **Lemma L7 (`fourCycle_ball_deriv_pos_or_midpoint`):** Exact rational bridge from the
  `ε = 1 / 4000` box `1/2 - ε ≤ b ≤ a ≤ 1/2 + ε`, `0 ≤ c ≤ ε`, `0 ≤ K ≤ ε` into Lemma L6.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace MincProblem8

open GyiresConjecture20
open GyiresConjecture20.Order4

/-! ## Section 1: Lemma L5 — Analytic `J_4`-Ball (`0 < s ≤ 1 / 5`) -/

private lemma two_Drow_add_four_Qcol_le (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * walshDrow Y + 4 * Qcol Y ≤ (frobNormSq Y) ^ 2 + frobNormSq (Y * Yᵀ) := by
  have hsos : 0 ≤
      (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2 + (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 +
      (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
      (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0) ^ 2 + (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) ^ 2 +
      (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) ^ 2 +
      (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0) ^ 2 + (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) ^ 2 +
      (Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) ^ 2 := by positivity
  have hid :
      (frobNormSq Y) ^ 2 + frobNormSq (Y * Yᵀ) - (2 * walshDrow Y + 4 * Qcol Y) =
      2 * ((Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) ^ 2 + (Y 0 0 * Y 1 2 + Y 0 2 * Y 1 0) ^ 2 +
        (Y 0 1 * Y 1 2 + Y 0 2 * Y 1 1) ^ 2 +
        (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0) ^ 2 + (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0) ^ 2 +
        (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1) ^ 2 +
        (Y 1 0 * Y 2 1 + Y 1 1 * Y 2 0) ^ 2 + (Y 1 0 * Y 2 2 + Y 1 2 * Y 2 0) ^ 2 +
        (Y 1 1 * Y 2 2 + Y 1 2 * Y 2 1) ^ 2) := by
    simp only [frobNormSq, walshDrow, Qcol, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  linarith

private lemma two_Dcol_add_four_Qrow_le (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * walshDcol Y + 4 * Qrow Y ≤ (frobNormSq Y) ^ 2 + frobNormSq (Y * Yᵀ) := by
  have h := two_Drow_add_four_Qcol_le Yᵀ
  have h1 : walshDrow Yᵀ = walshDcol Y := by
    simp [walshDrow, walshDcol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have h2 : Qcol Yᵀ = Qrow Y := by
    simp [Qcol, Qrow, Matrix.transpose_apply, Fin.sum_univ_three]
  have h3 : frobNormSq Yᵀ = frobNormSq Y := frobNormSq_transpose Y
  have h4 : frobNormSq (Yᵀ * Yᵀᵀ) = frobNormSq (Y * Yᵀ) := by
    rw [Matrix.transpose_transpose, frobNormSq_mul_transpose_comm Y]
  rw [h1, h2, h3, h4] at h
  exact h

private lemma Qcol_le_third_Dcol (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qcol Y ≤ walshDcol Y / 3 := by
  have h := Qrow_le_third_D Yᵀ
  dsimp only at h
  have h1 : Qrow Yᵀ = Qcol Y := by
    simp [Qrow, Qcol, Matrix.transpose_apply, Fin.sum_univ_three]
  have h2 : ((Yᵀ * Yᵀᵀ) 0 0) ^ 2 + ((Yᵀ * Yᵀᵀ) 1 1) ^ 2 + ((Yᵀ * Yᵀᵀ) 2 2) ^ 2 = walshDcol Y := by
    rw [Matrix.transpose_transpose]
    simp [walshDcol, Fin.sum_univ_three]
  rw [h1, h2] at h
  exact h

private lemma Qrow_le_third_Drow (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qrow Y ≤ walshDrow Y / 3 := by
  have h := Qrow_le_third_D Y
  dsimp only at h
  have h1 : ((Y * Yᵀ) 0 0) ^ 2 + ((Y * Yᵀ) 1 1) ^ 2 + ((Y * Yᵀ) 2 2) ^ 2 = walshDrow Y := by
    simp [walshDrow, Fin.sum_univ_three]
  rwa [h1] at h

lemma Qmat_le_fifth_s2_add_u (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat Y ≤ ((frobNormSq Y) ^ 2 + frobNormSq (Y * Yᵀ)) / 5 := by
  have h1 := two_Drow_add_four_Qcol_le Y
  have h2 := two_Dcol_add_four_Qrow_le Y
  have hr := Qrow_le_third_Drow Y
  have hc := Qcol_le_third_Dcol Y
  have hQ : Qmat Y = Qrow Y + Qcol Y := rfl
  linarith

lemma frobNormSq_mul_transpose_le_sq (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq (Y * Yᵀ) ≤ (frobNormSq Y) ^ 2 := by
  have hid : (frobNormSq Y) ^ 2 - frobNormSq (Y * Yᵀ) =
      2 * ((Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) ^ 2 + (Y 0 0 * Y 1 2 - Y 0 2 * Y 1 0) ^ 2 +
        (Y 0 1 * Y 1 2 - Y 0 2 * Y 1 1) ^ 2 +
        (Y 0 0 * Y 2 1 - Y 0 1 * Y 2 0) ^ 2 + (Y 0 0 * Y 2 2 - Y 0 2 * Y 2 0) ^ 2 +
        (Y 0 1 * Y 2 2 - Y 0 2 * Y 2 1) ^ 2 +
        (Y 1 0 * Y 2 1 - Y 1 1 * Y 2 0) ^ 2 + (Y 1 0 * Y 2 2 - Y 1 2 * Y 2 0) ^ 2 +
        (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) ^ 2) := by
    simp only [frobNormSq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hnn : 0 ≤ (frobNormSq Y) ^ 2 - frobNormSq (Y * Yᵀ) := by rw [hid]; positivity
  linarith

/-- **Lemma L5:** Analytic `J_4`-ball lower bound `bernA2 A ≥ s / 24 * (3 - 4 * √s - 6 * s)`
and strict positivity for `0 < s ≤ 1 / 5`. -/
theorem bernA2_ge_ball {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A / 24 * (3 - 4 * Real.sqrt (walshS A) - 6 * walshS A) ≤ bernA2 A := by
  set s := walshS A
  have hs0 : 0 ≤ s := walshS_nonneg A
  have hper_sq := perm3_sq_le_frob (walshY A)
  have hper_abs : |(walshY A).permanent| ≤ 2 / 9 * s * Real.sqrt s := by
    have hsq : (2 / 9 * s * Real.sqrt s) ^ 2 = (4 / 81) * s ^ 3 := by
      have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
      calc (2 / 9 * s * Real.sqrt s) ^ 2 = (4 / 81) * s ^ 2 * (Real.sqrt s) ^ 2 := by ring
        _ = (4 / 81) * s ^ 2 * s := by rw [hss]
        _ = (4 / 81) * s ^ 3 := by ring
    have hrhs_nn : 0 ≤ 2 / 9 * s * Real.sqrt s := by positivity
    have hle : (walshY A).permanent ^ 2 ≤ (2 / 9 * s * Real.sqrt s) ^ 2 := by
      rw [hsq]; exact hper_sq
    rw [abs_le]
    exact abs_le_of_sq_le_sq' hle hrhs_nn
  have hper_lb : -(2 / 9 * s * Real.sqrt s) ≤ (walshY A).permanent := (abs_le.mp hper_abs).1
  have hQ := Qmat_le_fifth_s2_add_u (walshY A)
  have hu_le : walshU A ≤ s ^ 2 := frobNormSq_mul_transpose_le_sq (walshY A)
  have hu_nn : 0 ≤ walshU A := frobNormSq_nonneg _
  have hquart : -(1 / 4 : ℝ) * s ^ 2 ≤ s ^ 2 / 8 + walshU A / 4 - 3 / 2 * Qmat (walshY A) := by
    change Qmat (walshY A) ≤ (s ^ 2 + walshU A) / 5 at hQ
    linarith
  have hA2 := bernA2_eq hA
  change bernA2 A = s / 8 + 3 / 4 * (walshY A).permanent + s ^ 2 / 8 + walshU A / 4 - 3 / 2 * Qmat (walshY A) at hA2
  have hcomb : s / 8 - 1 / 6 * s * Real.sqrt s - 1 / 4 * s ^ 2 ≤ bernA2 A := by
    linarith
  have hid : s / 24 * (3 - 4 * Real.sqrt s - 6 * s) = s / 8 - 1 / 6 * s * Real.sqrt s - 1 / 4 * s ^ 2 := by
    ring
  linarith

theorem j4_ball_bernA2_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hs_pos : 0 < walshS A) (hs_le : walshS A ≤ 1 / 5) :
    0 < bernA2 A := by
  have hball := bernA2_ge_ball hA
  set s := walshS A
  have hsqrt : Real.sqrt s < 9 / 20 := by
    have hs_lt : s < (9 / 20 : ℝ) ^ 2 := by linarith [show (1 / 5 : ℝ) < (9 / 20 : ℝ) ^ 2 by norm_num]
    have hnn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hs_pos.le]
  have hfac : 0 < 3 - 4 * Real.sqrt s - 6 * s := by linarith
  have hpos : 0 < s / 24 * (3 - 4 * Real.sqrt s - 6 * s) := mul_pos (by linarith) hfac
  exact hpos.trans_le hball

/-! ## Section 2: Exact Classification of All 72 Unordered 4-Cycle Pairs in `S_4` -/

lemma permMat_submatrix (P σ τ : Equiv.Perm (Fin 4)) :
    (permMat P).submatrix σ τ = permMat (τ⁻¹ * P * σ) := by
  ext i j
  simp only [Matrix.submatrix_apply, permMat, Matrix.of_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def]
  by_cases h : P (σ i) = τ j
  · have h' : τ.symm (P (σ i)) = j := (Equiv.symm_apply_eq τ).mpr h
    simp [h]
  · have h' : τ.symm (P (σ i)) ≠ j := fun heq => h ((Equiv.symm_apply_eq τ).mp heq)
    simp [h, h']

lemma IsFourCycle.conj {σ g : Equiv.Perm (Fin 4)} (hσ : IsFourCycle σ) :
    IsFourCycle (g * σ * g⁻¹) := by
  rcases hσ with ⟨⟨c, hc_ne, hc⟩, hcard⟩
  have hcyc : (g * σ * g⁻¹).IsCycle := by
    refine ⟨g c, ?_, fun y hy => ?_⟩
    · intro heq
      apply hc_ne
      apply g.injective
      simpa [Equiv.Perm.mul_apply] using heq
    · have hy' : σ (g⁻¹ y) ≠ g⁻¹ y := by
        intro heq
        apply hy
        simp only [Equiv.Perm.mul_apply]
        have h1 : g (σ (g⁻¹ y)) = g (g⁻¹ y) := congrArg g heq
        simpa using h1
      obtain ⟨k, hk⟩ := hc hy'
      refine ⟨k, ?_⟩
      have hpow : ∀ m : ℤ, ((g * σ * g⁻¹) ^ m) (g c) = g ((σ ^ m) c) := by
        intro m
        rw [_root_.conj_zpow]
        simp [Equiv.Perm.mul_apply]
      rw [hpow k, hk]
      simp
  refine ⟨hcyc, ?_⟩
  rw [Equiv.Perm.support_conj]
  simpa using hcard

lemma IsFourCycle.inv {σ : Equiv.Perm (Fin 4)} (hσ : IsFourCycle σ) :
    IsFourCycle σ⁻¹ := by
  refine ⟨hσ.1.inv, ?_⟩
  simpa using hσ.2

lemma isFourCycleMidpoint_submatrix_iff (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ τ : Equiv.Perm (Fin 4)) :
    IsFourCycleMidpoint (A.submatrix σ τ) ↔ IsFourCycleMidpoint A := by
  constructor
  · rintro ⟨P, Q, hPQ, hA⟩
    refine ⟨τ * P * σ⁻¹, τ * Q * σ⁻¹, ?_, ?_⟩
    · have hconj : (τ * P * σ⁻¹)⁻¹ * (τ * Q * σ⁻¹) = σ * (P⁻¹ * Q) * σ⁻¹ := by group
      rw [hconj]
      exact hPQ.conj
    · have hsub : A = (A.submatrix σ τ).submatrix (σ⁻¹ : Equiv.Perm (Fin 4)) (τ⁻¹ : Equiv.Perm (Fin 4)) := by
        ext i j; simp [Matrix.submatrix_apply]
      rw [hsub, hA]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hP := congr_fun (congr_fun (permMat_submatrix P σ⁻¹ τ⁻¹) i) j
      have hQ := congr_fun (congr_fun (permMat_submatrix Q σ⁻¹ τ⁻¹) i) j
      simp only [Matrix.submatrix_apply, inv_inv] at hP hQ
      rw [hP, hQ]
  · rintro ⟨P, Q, hPQ, rfl⟩
    refine ⟨τ⁻¹ * P * σ, τ⁻¹ * Q * σ, ?_, ?_⟩
    · have hconj : (τ⁻¹ * P * σ)⁻¹ * (τ⁻¹ * Q * σ) = σ⁻¹ * (P⁻¹ * Q) * σ := by group
      have hconj' : σ⁻¹ * (P⁻¹ * Q) * σ = σ⁻¹ * (P⁻¹ * Q) * (σ⁻¹)⁻¹ := by simp
      rw [hconj, hconj']
      exact hPQ.conj
    · ext i j
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hP := congr_fun (congr_fun (permMat_submatrix P σ τ) i) j
      have hQ := congr_fun (congr_fun (permMat_submatrix Q σ τ) i) j
      simp only [Matrix.submatrix_apply] at hP hQ
      rw [hP, hQ]

lemma stdFourCycle_isFourCycle : IsFourCycle stdFourCycle := by
  have hsupp : stdFourCycle.support = Finset.univ := by
    ext i; fin_cases i <;> decide
  have hcyc : stdFourCycle.IsCycle := by
    refine ⟨0, by decide, fun x _ => ?_⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨hcyc, by rw [hsupp]; decide⟩

lemma isFourCycleMidpoint_std : IsFourCycleMidpoint stdFourCycleMidpoint :=
  ⟨1, stdFourCycle, by simpa using stdFourCycle_isFourCycle, rfl⟩

lemma walshS_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 4)) :
    walshS (A.submatrix σ τ) = walshS A := by
  rw [walshS_eq_frobNormSq_sub _ (hA.submatrix_perm σ τ), walshS_eq_frobNormSq_sub _ hA]
  have hsub : A.submatrix σ τ - J_mat 4 = (A - J_mat 4).submatrix σ τ := by
    ext i j; simp [J_mat_apply]
  rw [hsub]
  unfold frobNormSq
  rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ (fun j => ((A - J_mat 4) (σ i) j) ^ 2)]
  rfl

lemma walshY_perm_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 4)) :
    (walshY (A.submatrix σ τ)).permanent = (walshY A).permanent := by
  have h1 := perm3_eq_sum_cubes (walshY (A.submatrix σ τ))
  have h2 := perm3_eq_sum_cubes (walshY A)
  have hs1 : H4 * blockDiag0 (walshY (A.submatrix σ τ)) * H4 = A.submatrix σ τ - J_mat 4 :=
    (A_sub_J4_eq_H4_blockDiag0 (hA.submatrix_perm σ τ)).symm
  have hs2 : H4 * blockDiag0 (walshY A) * H4 = A - J_mat 4 :=
    (A_sub_J4_eq_H4_blockDiag0 hA).symm
  rw [hs1] at h1; rw [hs2] at h2
  have hsub : A.submatrix σ τ - J_mat 4 = (A - J_mat 4).submatrix σ τ := by
    ext i j; simp [J_mat_apply]
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, ((A.submatrix σ τ - J_mat 4) i j) ^ 3) =
      ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 3 := by
    rw [hsub, ← Equiv.sum_comp σ (fun i => ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 3)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp τ (fun j => ((A - J_mat 4) (σ i) j) ^ 3)]
    rfl
  linarith

lemma bernA0_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 4)) :
    bernA0 (A.submatrix σ τ) = bernA0 A := by
  rw [bernA0_eq (hA.submatrix_perm σ τ), bernA0_eq hA, walshS_submatrix_perm hA]

lemma bernA1_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 4)) :
    bernA1 (A.submatrix σ τ) = bernA1 A := by
  rw [bernA1_eq (hA.submatrix_perm σ τ), bernA1_eq hA,
    walshS_submatrix_perm hA, walshY_perm_submatrix_perm hA]

lemma bernA2_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 4)) :
    bernA2 (A.submatrix σ τ) = bernA2 A := by
  unfold bernA2
  rw [permanent_submatrix_perm,
    sigma3_walsh (hA.submatrix_perm σ τ), sigma3_walsh hA,
    walshS_submatrix_perm hA, walshY_perm_submatrix_perm hA]

lemma permMat_isDoublyStochastic (P : Equiv.Perm (Fin 4)) :
    IsDoublyStochastic (permMat P) := by
  refine ⟨fun i j => by unfold permMat; dsimp; split_ifs <;> norm_num, fun i => ?_, fun j => ?_⟩
  · simp [permMat]
  · simp only [permMat, Matrix.of_apply]
    have hex : (∑ i : Fin 4, if P i = j then (1 : ℝ) else 0) =
        ∑ i : Fin 4, if i = P⁻¹ j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : P i = j ↔ i = P⁻¹ j := by
        constructor <;> intro h
        · rw [← h]; simp
        · rw [h]; simp
      simp [heq]
    rw [hex, Finset.sum_ite_eq']
    simp

lemma stdFourCycleMidpoint_isDoublyStochastic :
    IsDoublyStochastic stdFourCycleMidpoint := by
  have h := (permMat_isDoublyStochastic 1).convex
    (permMat_isDoublyStochastic stdFourCycle) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  ext i j
  simp [stdFourCycleMidpoint, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma isFourCycleMidpoint_isDoublyStochastic {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsFourCycleMidpoint A) : IsDoublyStochastic A := by
  rcases hA with ⟨P, Q, _, rfl⟩
  have h := (permMat_isDoublyStochastic P).convex
    (permMat_isDoublyStochastic Q) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma bernA2_stdFourCycleMidpoint :
    bernA2 stdFourCycleMidpoint = 0 ∧
      bernA0 stdFourCycleMidpoint = 1 / 8 ∧
      bernA1 stdFourCycleMidpoint = 1 / 8 := by
  have hA := stdFourCycleMidpoint_isDoublyStochastic
  have hY : walshY stdFourCycleMidpoint =
      Matrix.of ![![(1 / 2 : ℝ), 0, -1 / 2], ![0, 0, 0], ![1 / 2, 0, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [walshY, walshBlock, H4, stdFourCycleMidpoint, permMat, stdFourCycle,
        Matrix.mul_apply, Fin.sum_univ_four]
      try norm_num
  have hS : walshS stdFourCycleMidpoint = 1 := by
    simp [walshS, frobNormSq, hY, Fin.sum_univ_three]; norm_num
  have hU : walshU stdFourCycleMidpoint = 1 / 2 := by
    simp [walshU, walshZ, frobNormSq, hY, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    norm_num
  have hperY : (walshY stdFourCycleMidpoint).permanent = 0 := by
    rw [permanent_fin3, hY]; simp
  have hQ : Qmat (walshY stdFourCycleMidpoint) = 1 / 4 := by
    simp [Qmat, Qrow, Qcol, hY, Fin.sum_univ_three]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [bernA2_eq hA, hS, hperY, hU, hQ]; norm_num
  · rw [bernA0_eq hA, hS]
  · rw [bernA1_eq hA, hS, hperY]; norm_num

private lemma fourCycle_conj_to_std {σ : Equiv.Perm (Fin 4)} (hσ : IsFourCycle σ) :
    ∃ g : Equiv.Perm (Fin 4), g * stdFourCycle * g⁻¹ = σ := by
  have hnf : ∀ i : Fin 4, σ i ≠ i := by
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hσ.2)
    intro i; exact Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ i)
  have h01 : σ 0 ≠ 0 := hnf 0
  have h12 : σ (σ 0) ≠ σ 0 := hnf (σ 0)
  have h20 : σ (σ 0) ≠ 0 := by
    intro heq
    have hpow : ∀ n : ℕ, (σ ^ n) 0 = 0 ∨ (σ ^ n) 0 = σ 0 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h]; exact heq
    have hinv0 : σ⁻¹ 0 = σ 0 := by
      apply σ.injective; simp [heq]
    have hinv1 : σ⁻¹ (σ 0) = 0 := by simp
    have hpow_z : ∀ k : ℤ, (σ ^ k) 0 = 0 ∨ (σ ^ k) 0 = σ 0 := by
      intro k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact hpow n
      · induction n with
        | zero => left; rfl
        | succ n ih =>
          have hz : (σ ^ (-(↑(n + 1) : ℤ))) 0 = σ⁻¹ ((σ ^ (-(n : ℤ))) 0) := by
            have : (-(↑(n + 1) : ℤ)) = -1 + (-(n : ℤ)) := by omega
            rw [this, _root_.zpow_add, _root_.zpow_neg_one]; rfl
          rw [hz]
          rcases ih with h | h
          · right; rw [h, hinv0]
          · left; rw [h, hinv1]
    have hmem : ∀ x : Fin 4, x = 0 ∨ x = σ 0 := fun x => by
      obtain ⟨k, hk⟩ := hσ.1.sameCycle h01 (hnf x)
      rw [← hk]; exact hpow_z k
    have hle2 : (Finset.univ : Finset (Fin 4)) ⊆ {0, σ 0} := fun x _ => by
      rcases hmem x with rfl | rfl <;> simp
    have hc := Finset.card_le_card hle2
    have hc4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    have hc2 : ({0, σ 0} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    omega
  have h32 : σ (σ (σ 0)) ≠ σ (σ 0) := hnf (σ (σ 0))
  have h31 : σ (σ (σ 0)) ≠ σ 0 := fun h => h20 (σ.injective h)
  have h30 : σ (σ (σ 0)) ≠ 0 := by
    intro heq
    have hsub : ({0, σ 0, σ (σ 0)} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12.symm]
      · simp [h01.symm, h20.symm]
    obtain ⟨w, hw⟩ : ∃ w : Fin 4, w ∉ ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) := by
      by_contra hall; push Not at hall
      have huniv : ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr hall
      have hc : (4 : ℕ) = 3 := by rw [← Fintype.card_fin 4, ← Finset.card_univ, ← huniv, hsub]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hsw : σ w = w := by
      have hs4 : (insert w ({0, σ 0, σ (σ 0)} : Finset (Fin 4))).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hw.1, hw.2.1, hw.2.2]), hsub]
      have huniv := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hs4)
      have hmem : σ w ∈ insert w ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) := by
        rw [huniv]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact h
      · exact False.elim (hw.2.2 (σ.injective (h.trans heq.symm)))
      · exact False.elim (hw.1 (σ.injective h))
      · exact False.elim (hw.2.1 (σ.injective h))
    exact hnf w hsw
  have h4 : σ (σ (σ (σ 0))) = 0 := by
    have hs4 : ({0, σ 0, σ (σ 0), σ (σ (σ 0))} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h32.symm]
      · simp [h12.symm, h31.symm]
      · simp [h01.symm, h20.symm, h30.symm]
    have huniv := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hs4)
    have hmem : σ (σ (σ (σ 0))) ∈ ({0, σ 0, σ (σ 0), σ (σ (σ 0))} : Finset (Fin 4)) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact False.elim (h30 (σ.injective h))
    · exact False.elim (h31 (σ.injective h))
    · exact False.elim (h32 (σ.injective h))
  let f : Fin 4 → Fin 4 := fun i =>
    match i with | 0 => 0 | 1 => σ 0 | 2 => σ (σ 0) | 3 => σ (σ (σ 0))
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact False.elim (h01 hab.symm) | exact False.elim (h20 hab.symm) |
        exact False.elim (h30 hab.symm) | exact False.elim (h01 hab) |
        exact False.elim (h12 hab.symm) | exact False.elim (h31 hab.symm) |
        exact False.elim (h20 hab) | exact False.elim (h12 hab) |
        exact False.elim (h32 hab.symm) | exact False.elim (h30 hab)
  let g : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨g, ?_⟩
  apply Equiv.Perm.ext
  intro i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hgi : ∀ x : Fin 4, g (stdFourCycle x) = σ (g x) := by
    intro x
    fin_cases x <;> simp [g, f, stdFourCycle, h4]
  have h1 := hgi (g⁻¹ i)
  simpa using h1

lemma isFourCycleMidpoint_submatrix_std {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsFourCycleMidpoint A) :
    ∃ σ τ : Equiv.Perm (Fin 4), A.submatrix σ τ = stdFourCycleMidpoint := by
  rcases hA with ⟨P, Q, hPQ, rfl⟩
  obtain ⟨g, hg⟩ := fourCycle_conj_to_std hPQ
  refine ⟨g, P * g, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
    stdFourCycleMidpoint, permMat, Matrix.of_apply, smul_eq_mul]
  have h1 : (P (g i) = (P * g) j) ↔ ((1 : Equiv.Perm (Fin 4)) i = j) := by
    simp [Equiv.Perm.mul_apply, P.injective.eq_iff, g.injective.eq_iff]
  have h2 : (Q (g i) = (P * g) j) ↔ (stdFourCycle i = j) := by
    have heq : (Q (g i) = P (g j)) ↔ ((P⁻¹ * Q) (g i) = g j) := by
      simp [Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
    have hconj : ((P⁻¹ * Q) (g i) = g j) ↔ (stdFourCycle i = j) := by
      rw [← hg]
      simp [Equiv.Perm.mul_apply, g.injective.eq_iff]
    simpa [Equiv.Perm.mul_apply] using heq.trans hconj
  simp only [h1, h2]

lemma bernA2_eq_zero_of_fourCycleMidpoint {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsFourCycleMidpoint A) :
    bernA2 A = 0 ∧ bernA0 A = 1 / 8 ∧ bernA1 A = 1 / 8 := by
  obtain ⟨σ, τ, hsub⟩ := isFourCycleMidpoint_submatrix_std hA
  have hds := isFourCycleMidpoint_isDoublyStochastic hA
  have h2 := bernA2_submatrix_perm hds σ τ
  have h0 := bernA0_submatrix_perm hds σ τ
  have h1 := bernA1_submatrix_perm hds σ τ
  rw [hsub] at h2 h0 h1
  obtain ⟨e2, e0, e1⟩ := bernA2_stdFourCycleMidpoint
  exact ⟨h2.symm.trans e2, h0.symm.trans e0, h1.symm.trans e1⟩

/-- Boolean recognizer for `4`-cycles in `Equiv.Perm (Fin 4)`: derangement with `σ (σ 0) ≠ 0`. -/
def isFourCycleBool (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∀ i : Fin 4, σ i ≠ i) && decide (σ (σ 0) ≠ 0)

lemma isFourCycleBool_iff (σ : Equiv.Perm (Fin 4)) :
    isFourCycleBool σ = true ↔ IsFourCycle σ := by
  constructor
  · intro h
    simp only [isFourCycleBool, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hnf, h2⟩
    have hsupp : σ.support = Finset.univ := by
      ext i; simp [Equiv.Perm.mem_support, hnf i]
    have hcard : σ.support.card = 4 := by rw [hsupp]; decide
    have h01 : σ 0 ≠ 0 := hnf 0
    have h12 : σ (σ 0) ≠ σ 0 := hnf (σ 0)
    have h3_ne_2 : σ (σ (σ 0)) ≠ σ (σ 0) := hnf (σ (σ 0))
    have h3_ne_1 : σ (σ (σ 0)) ≠ σ 0 := fun heq => h2 (σ.injective heq)
    have h3_ne_0 : σ (σ (σ 0)) ≠ 0 := by
      intro heq
      have hsub : ({0, σ 0, σ (σ 0)} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12.symm]
        · simp [h01.symm, h2.symm]
      have hdiff : ∃ w : Fin 4, w ∉ ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) := by
        by_contra hall
        push Not at hall
        have huniv : ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr hall
        have : (4 : ℕ) = 3 := by rw [← Fintype.card_fin 4, ← Finset.card_univ, ← huniv, hsub]
        omega
      obtain ⟨w, hw⟩ := hdiff
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hsw_ne0 : σ w ≠ 0 := fun h0 => hw.2.2 (σ.injective (h0.trans heq.symm))
      have hsw_ne1 : σ w ≠ σ 0 := fun h1 => hw.1 (σ.injective h1)
      have hsw_ne2 : σ w ≠ σ (σ 0) := fun h2' => hw.2.1 (σ.injective h2')
      have hsw_eq : σ w = w := by
        have h4 : ∀ x : Fin 4, x = 0 ∨ x = σ 0 ∨ x = σ (σ 0) ∨ x = w := by
          intro x
          by_cases hx : x ∈ ({0, σ 0, σ (σ 0)} : Finset (Fin 4))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> tauto
          · have hsub4 : (insert x ({0, σ 0, σ (σ 0)} : Finset (Fin 4))).card = 4 := by
              rw [Finset.card_insert_of_notMem hx, hsub]
            have huniv4 := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hsub4)
            have hw4 : w ∈ insert x ({0, σ 0, σ (σ 0)} : Finset (Fin 4)) := by
              rw [huniv4]; exact Finset.mem_univ w
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
            rcases hw4 with rfl | hw0 | hw1 | hw2
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact False.elim (hw.1 hw0)
            · exact False.elim (hw.2.1 hw1)
            · exact False.elim (hw.2.2 hw2)
        rcases h4 (σ w) with h0 | h1 | h2' | h3
        · exact False.elim (hsw_ne0 h0)
        · exact False.elim (hsw_ne1 h1)
        · exact False.elim (hsw_ne2 h2')
        · exact h3
      exact hnf w hsw_eq
    have hcyc : σ.IsCycle := by
      refine ⟨0, h01, fun x _ => ?_⟩
      have h4 : ∀ y : Fin 4, y = 0 ∨ y = σ 0 ∨ y = σ (σ 0) ∨ y = σ (σ (σ 0)) := by
        have hs3 : ({0, σ 0, σ (σ 0), σ (σ (σ 0))} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h3_ne_2.symm]
          · simp [h12.symm, h3_ne_1.symm]
          · simp [h01.symm, h2.symm, h3_ne_0.symm]
        have huniv := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hs3)
        intro y
        have hy : y ∈ ({0, σ 0, σ (σ 0), σ (σ (σ 0))} : Finset (Fin 4)) := by
          rw [huniv]; exact Finset.mem_univ y
        simpa [Finset.mem_insert, Finset.mem_singleton] using hy
      rcases h4 x with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact ⟨hcyc, hcard⟩
  · rintro ⟨hcyc, hcard⟩
    have hsupp : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    have hnf : ∀ i : Fin 4, σ i ≠ i := fun i => by
      have hi : i ∈ σ.support := by rw [hsupp]; exact Finset.mem_univ i
      exact (Equiv.Perm.mem_support.mp hi)
    have h2 : σ (σ 0) ≠ 0 := by
      intro heq
      have hpow : ∀ n : ℕ, (σ ^ n) 0 = 0 ∨ (σ ^ n) 0 = σ 0 := by
        intro n
        induction n with
        | zero => left; rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · right; rw [h]
          · left; rw [h]; exact heq
      have hinv0 : σ⁻¹ 0 = σ 0 := by
        apply σ.injective; simp [heq]
      have hinv1 : σ⁻¹ (σ 0) = 0 := by simp
      have hpow_z : ∀ k : ℤ, (σ ^ k) 0 = 0 ∨ (σ ^ k) 0 = σ 0 := by
        intro k
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpow n
        · induction n with
          | zero => left; rfl
          | succ n ih =>
            have hz : (σ ^ (-(↑(n + 1) : ℤ))) 0 = σ⁻¹ ((σ ^ (-(n : ℤ))) 0) := by
              have : (-(↑(n + 1) : ℤ)) = -1 + (-(n : ℤ)) := by omega
              rw [this, _root_.zpow_add, _root_.zpow_neg_one]; rfl
            rw [hz]
            rcases ih with h | h
            · right; rw [h, hinv0]
            · left; rw [h, hinv1]
      have hmem : ∀ x : Fin 4, x = 0 ∨ x = σ 0 := fun x => by
        have h01 : σ 0 ≠ 0 := hnf 0
        have hnx : σ x ≠ x := hnf x
        obtain ⟨k, hk⟩ := hcyc.sameCycle h01 hnx
        rw [← hk]
        exact hpow_z k
      have hle2 : (Finset.univ : Finset (Fin 4)) ⊆ {0, σ 0} := fun x _ => by
        rcases hmem x with rfl | rfl <;> simp
      have hc2 := Finset.card_le_card hle2
      have hc4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      have hc_pair : ({0, σ 0} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      omega
    simp only [isFourCycleBool, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hnf, h2⟩

private def isFourCycleMulBool (i j : Fin 24) : Bool :=
  let f : Fin 4 → Fin 4 := fun x => perm4InvVal i (perm4Val j x)
  decide (f 0 ≠ 0 ∧ f 1 ≠ 1 ∧ f 2 ≠ 2 ∧ f 3 ≠ 3 ∧ f (f 0) ≠ 0)

private lemma isFourCycleMulBool_eq (i j : Fin 24) :
    isFourCycleMulBool i j = isFourCycleBool ((perm4OfFin i)⁻¹ * perm4OfFin j) := by
  rw [Bool.eq_iff_iff]
  simp only [isFourCycleMulBool, isFourCycleBool, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, perm4OfFin, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk]
  constructor
  · rintro ⟨h0, h1, h2, h3, hf⟩
    refine ⟨fun x => ?_, hf⟩
    fin_cases x <;> assumption
  · rintro ⟨hall, hf⟩
    exact ⟨hall 0, hall 1, hall 2, hall 3, hf⟩

/-- Exact count of all `72` unordered pairs `{P, Q} ⊂ S_4` with `P⁻¹ * Q` a `4`-cycle
(represented via canonical ordering `i < j` in `Fin 24`). -/
theorem fourCycle_ordered_pairs_card :
    ((Finset.univ : Finset (Fin 24 × Fin 24)).filter
      (fun p => p.1 < p.2 ∧ isFourCycleBool ((perm4OfFin p.1)⁻¹ * perm4OfFin p.2))).card = 72 := by
  have hsplit :
      ((Finset.univ : Finset (Fin 24 × Fin 24)).filter
        (fun p => p.1 < p.2 ∧ isFourCycleBool ((perm4OfFin p.1)⁻¹ * perm4OfFin p.2))).card =
      ∑ i : Fin 24, ((Finset.univ : Finset (Fin 24)).filter
        (fun j => i < j ∧ isFourCycleMulBool i j)).card := by
    simp only [Finset.card_filter, isFourCycleMulBool_eq]
    rw [← Fintype.sum_prod_type']
  rw [hsplit]
  decide

/-! ## Section 3: Lemma L6 — Exact Taylor Expansion Around `stdFourCycleMidpoint` -/

/-- Exact minimum of `psiH3 R = R^2 / 4 - 3/2 * q*(R)` on `1/3 ≤ R ≤ 1` is `-1/32` (at `R = 1/2`). -/
lemma psiH3_ge_neg_inv32 {R : ℝ} (h1 : 1 / 3 ≤ R) (h2 : R ≤ 1) :
    -(1 / 32 : ℝ) ≤ psiH3 R := by
  unfold psiH3 qStar
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · rw [if_pos (le_refl _)]
    norm_num
  · rcases le_or_gt R (1 / 2) with h12 | h12
    · rw [if_neg (by linarith), if_pos h12]
      set t := Real.sqrt (6 * R - 2)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = 6 * R - 2 := Real.sq_sqrt (by linarith)
      have hR : R = (t ^ 2 + 2) / 6 := by linarith
      have ht_le : t ≤ 1 := by nlinarith
      have hid : ((R ^ 2 / 4 - 3 / 2 * ((16 + 8 * t ^ 3 + 3 * t ^ 4) / 432)) - (-(1 / 32))) =
          (1 - t) * (1 + t + 9 * t ^ 2 + t ^ 3) / 288 := by
        rw [hR]; ring
      have hnn : 0 ≤ (1 - t) * (1 + t + 9 * t ^ 2 + t ^ 3) / 288 := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    · rw [if_neg (by linarith), if_neg (by linarith)]
      have hid : (R ^ 2 / 4 - 3 / 2 * ((1 - R) ^ 2 / 4)) - (-(1 / 32 : ℝ)) =
          (R - 1 / 2) * (11 / 2 - R) / 8 := by ring
      have hnn : 0 ≤ (R - 1 / 2) * (11 / 2 - R) / 8 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith

/-- On `0 ≤ R ≤ 1/3`, `psiH3 R = -R^2 / 4`. -/
lemma psiH3_eq_small {R : ℝ} (hR : R ≤ 1 / 3) :
    psiH3 R = -(R ^ 2 / 4) := by
  unfold psiH3 qStar
  rw [if_pos hR]
  ring

/-- `bernA2_ge_H3` retaining the slack `3/2 * (s / 8 - Qcol (walshY A))`. -/
lemma bernA2_ge_H3_with_Qcol {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (2 * (walshS A) ^ 2 + 5 * walshS A - 6) / 16 + walshK A / 4 +
        psiH3 (walshZ A 0 0) + psiH3 (walshZ A 1 1) + psiH3 (walshZ A 2 2) +
        (3 / 2 : ℝ) * (walshS A / 8 - Qcol (walshY A)) ≤ bernA2 A := by
  have hgB3 : ∑ i : Fin 4, ((∑ j : Fin 4, (A i j) ^ 2 - 1 / 2) * (1 - ∑ j : Fin 4, (A i j) ^ 2)) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, (A i j) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := sum_cube_ge_m3 (fun j => hA.nonneg i j) (hA.row_sum i)
    exact g3_ge_B3_all hb.1 hb.2.1
  have hsum_r : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2 = 1 + walshS A := by
    have hE : ∀ i j : Fin 4,
        (A i j) ^ 2 = 1 / 16 + 1 / 2 * (A - J_mat 4) i j + ((A - J_mat 4) i j) ^ 2 := by
      intro i j
      have : A i j = 1 / 4 + (A - J_mat 4) i j := by simp [J_mat_apply]
      rw [this]; ring
    simp_rw [hE, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsumE : ∑ i : Fin 4, ∑ j : Fin 4, (A - J_mat 4) i j = 0 := by
      simp_rw [hA.sub_J_mat_row_sum (by norm_num)]; simp
    have hE2 : ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 2 = walshS A :=
      (walshS_eq_frobNormSq_sub A hA).symm
    rw [hsumE, hE2]
    ring
  have hB3_eval : ∑ i : Fin 4, ((∑ j : Fin 4, (A i j) ^ 2 - 1 / 2) * (1 - ∑ j : Fin 4, (A i j) ^ 2)) =
      (-(walshS A) ^ 2 + 4 * walshS A - 3) / 4 - walshK A / 2 := by
    have hsimp : ∀ i : Fin 4,
        (∑ j : Fin 4, (A i j) ^ 2 - 1 / 2) * (1 - ∑ j : Fin 4, (A i j) ^ 2) =
        -(∑ j : Fin 4, (A i j) ^ 2) ^ 2 + (3 / 2 : ℝ) * (∑ j : Fin 4, (A i j) ^ 2) - 1 / 2 := by
      intro i; ring
    simp_rw [hsimp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [row_sq_sum_eq hA, hsum_r]
    ring
  have hQr := Qrow_le_sum_qStar hA
  have hQ : Qmat (walshY A) ≤
      qStar (walshZ A 0 0) + qStar (walshZ A 1 1) + qStar (walshZ A 2 2) + Qcol (walshY A) := by
    change Qrow (walshY A) + Qcol (walshY A) ≤ _
    simp only [Fin.sum_univ_three] at hQr
    linarith
  have hm3 := bernA2_ge_row_m3 hA
  have hUDK := walshU_eq_D_add_K A
  have hD : walshD A = (walshZ A 0 0) ^ 2 + (walshZ A 1 1) ^ 2 + (walshZ A 2 2) ^ 2 := rfl
  unfold psiH3
  linarith

/-- The `8` zero positions of `stdFourCycleMidpoint = (I_4 + C_4) / 2`. -/
def fourCycleZeros : Fin 8 → Fin 4 × Fin 4
  | 0 => (0, 2) | 1 => (0, 3) | 2 => (1, 0) | 3 => (1, 3)
  | 4 => (2, 0) | 5 => (2, 1) | 6 => (3, 1) | 7 => (3, 2)

/-- Tangent direction `V = C_4 - I_4` along the `4`-cycle edge. -/
noncomputable def fcVMat : Matrix (Fin 4) (Fin 4) ℝ :=
  permMat stdFourCycle - permMat 1

private def fcA0Int : Fin 4 → Fin 4 → ℤ :=
  ![![4, 4, 0, 0], ![0, 4, 4, 0], ![0, 0, 4, 4], ![4, 0, 0, 4]]

private def fcVInt : Fin 4 → Fin 4 → ℤ :=
  ![![-8, 8, 0, 0], ![0, -8, 8, 0], ![0, 0, -8, 8], ![8, 0, 0, -8]]

private def fcEInt : Fin 8 → Fin 4 → Fin 4 → ℤ
  | 0 => ![![-3, -5, 8, 0], ![0, 5, -5, 0], ![0, 0, -3, 3], ![3, 0, 0, -3]]
  | 1 => ![![-5, -3, 0, 8], ![0, 3, -3, 0], ![0, 0, 3, -3], ![5, 0, 0, -5]]
  | 2 => ![![-5, 5, 0, 0], ![8, -5, -3, 0], ![0, 0, 3, -3], ![-3, 0, 0, 3]]
  | 3 => ![![-3, 3, 0, 0], ![0, -3, -5, 8], ![0, 0, 5, -5], ![3, 0, 0, -3]]
  | 4 => ![![-3, 3, 0, 0], ![0, -3, 3, 0], ![8, 0, -3, -5], ![-5, 0, 0, 5]]
  | 5 => ![![3, -3, 0, 0], ![0, -5, 5, 0], ![0, 8, -5, -3], ![-3, 0, 0, 3]]
  | 6 => ![![5, -5, 0, 0], ![0, -3, 3, 0], ![0, 0, -3, 3], ![-5, 8, 0, -3]]
  | 7 => ![![3, -3, 0, 0], ![0, 3, -3, 0], ![0, 0, -5, 5], ![-3, 0, 8, -5]]

/-- Basis matrix `E_k` (`k : Fin 8`) in `Matrix (Fin 4) (Fin 4) ℝ`, scaled from `fcEInt`. -/
noncomputable def fcEMat (k : Fin 8) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (fcEInt k i j : ℝ) / 8

/-- Signed coordinate `δ = (∑_{C_4} A - ∑_{I_4} A) / 8` along `V = C_4 - I_4`. -/
noncomputable def fcDelta (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ((A 0 1 + A 1 2 + A 2 3 + A 3 0) - (A 0 0 + A 1 1 + A 2 2 + A 3 3)) / 8

/-- Nonnegative zero-slot coordinates `z_k = A (fourCycleZeros k)` (`k : Fin 8`). -/
noncomputable def fcZVec (A : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 8) : ℝ :=
  A (fourCycleZeros k).1 (fourCycleZeros k).2

/-- Total off-support mass `z = ∑_{k=0}^7 z_k`. -/
noncomputable def fcZSum (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ k : Fin 8, fcZVec A k

lemma fcEMat_entry_abs_le_one (k : Fin 8) (i j : Fin 4) : |fcEMat k i j| ≤ 1 := by
  have h8 : ∀ k : Fin 8, ∀ i j : Fin 4, -8 ≤ fcEInt k i j ∧ fcEInt k i j ≤ 8 := by decide
  have hk := h8 k i j
  have hlo : (-8 : ℝ) ≤ (fcEInt k i j : ℝ) := by exact_mod_cast hk.1
  have hhi : (fcEInt k i j : ℝ) ≤ 8 := by exact_mod_cast hk.2
  simp only [fcEMat, Matrix.of_apply]
  rw [abs_le]
  constructor <;> linarith

lemma fourCycle_decompose {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    A = stdFourCycleMidpoint + (fcDelta A) • fcVMat + ∑ k : Fin 8, (fcZVec A k) • fcEMat k := by
  have hr0 : A 0 0 + A 0 1 + A 0 2 + A 0 3 = 1 := by simpa [Fin.sum_univ_four] using hA.row_sum 0
  have hr1 : A 1 0 + A 1 1 + A 1 2 + A 1 3 = 1 := by simpa [Fin.sum_univ_four] using hA.row_sum 1
  have hr2 : A 2 0 + A 2 1 + A 2 2 + A 2 3 = 1 := by simpa [Fin.sum_univ_four] using hA.row_sum 2
  have hr3 : A 3 0 + A 3 1 + A 3 2 + A 3 3 = 1 := by simpa [Fin.sum_univ_four] using hA.row_sum 3
  have hc0 : A 0 0 + A 1 0 + A 2 0 + A 3 0 = 1 := by simpa [Fin.sum_univ_four] using hA.col_sum 0
  have hc1 : A 0 1 + A 1 1 + A 2 1 + A 3 1 = 1 := by simpa [Fin.sum_univ_four] using hA.col_sum 1
  have hc2 : A 0 2 + A 1 2 + A 2 2 + A 3 2 = 1 := by simpa [Fin.sum_univ_four] using hA.col_sum 2
  have hc3 : A 0 3 + A 1 3 + A 2 3 + A 3 3 = 1 := by simpa [Fin.sum_univ_four] using hA.col_sum 3
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_eight, fcDelta, fcZVec, fourCycleZeros, fcEMat, fcEInt, fcVMat,
      stdFourCycleMidpoint, permMat, stdFourCycle, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
     norm_num [Fin.ext_iff] <;> linarith)

lemma fcZSum_eq_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    fcZSum A = 2 - (walshY A 0 0 - walshY A 0 2) - (walshY A 2 0 + walshY A 2 2) := by
  have hAeq : H4 * blockDiag1 (walshY A) * H4 = A := (A_eq_H4_blockDiag1 hA).symm
  have hent : ∀ i j : Fin 4, A i j = (H4 * blockDiag1 (walshY A) * H4) i j := fun i j =>
    congr_fun (congr_fun hAeq.symm i) j
  simp only [fcZSum, fcZVec, fourCycleZeros, Fin.sum_univ_eight]
  rw [hent 0 2, hent 0 3, hent 1 0, hent 1 3, hent 2 0, hent 2 1, hent 3 1, hent 3 2]
  simp only [H4_blockDiag1_apply, walshE]
  norm_num [Fin.ext_iff]
  ring

lemma fcDelta_eq_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    fcDelta A = (-(walshY A 0 0 + walshY A 0 2) + (walshY A 2 0 - walshY A 2 2) -
      2 * walshY A 1 1) / 8 := by
  have hAeq : H4 * blockDiag1 (walshY A) * H4 = A := (A_eq_H4_blockDiag1 hA).symm
  have hent : ∀ i j : Fin 4, A i j = (H4 * blockDiag1 (walshY A) * H4) i j := fun i j =>
    congr_fun (congr_fun hAeq.symm i) j
  simp only [fcDelta]
  rw [hent 0 1, hent 1 2, hent 2 3, hent 3 0, hent 0 0, hent 1 1, hent 2 2, hent 3 3]
  simp only [H4_blockDiag1_apply, walshE]
  norm_num [Fin.ext_iff]
  ring

private lemma fcA0Int_eq (i j : Fin 4) : stdFourCycleMidpoint i j = (fcA0Int i j : ℝ) / 8 := by
  fin_cases i <;> fin_cases j <;>
  · simp [stdFourCycleMidpoint, permMat, stdFourCycle, fcA0Int, Matrix.smul_apply,
      Matrix.of_apply]
    try norm_num

private lemma fcVInt_eq (i j : Fin 4) : fcVMat i j = (fcVInt i j : ℝ) / 8 := by
  fin_cases i <;> fin_cases j <;>
  · simp [fcVMat, permMat, stdFourCycle, fcVInt, Matrix.sub_apply, Matrix.of_apply]
    try norm_num

/-! ### Abstract 4-tuple and 3-tuple Taylor lemmas for `decide`-assisted L6 -/

private lemma prod4_taylor (a v u : Fin 4 → ℝ) (δ : ℝ) :
    (∏ i : Fin 4, (a i + δ * v i + u i)) =
      (a 0 * a 1 * a 2 * a 3 +
       δ * (v 0 * a 1 * a 2 * a 3 + a 0 * v 1 * a 2 * a 3 + a 0 * a 1 * v 2 * a 3 + a 0 * a 1 * a 2 * v 3) +
       δ ^ 2 * (v 0 * v 1 * a 2 * a 3 + v 0 * a 1 * v 2 * a 3 + v 0 * a 1 * a 2 * v 3 +
                a 0 * v 1 * v 2 * a 3 + a 0 * v 1 * a 2 * v 3 + a 0 * a 1 * v 2 * v 3) +
       δ ^ 3 * (a 0 * v 1 * v 2 * v 3 + v 0 * a 1 * v 2 * v 3 + v 0 * v 1 * a 2 * v 3 + v 0 * v 1 * v 2 * a 3) +
       δ ^ 4 * (v 0 * v 1 * v 2 * v 3)) +
      (u 0 * (a 1 * a 2 * a 3 + δ * (v 1 * a 2 * a 3 + a 1 * v 2 * a 3 + a 1 * a 2 * v 3) +
              δ ^ 2 * (a 1 * v 2 * v 3 + v 1 * a 2 * v 3 + v 1 * v 2 * a 3) + δ ^ 3 * (v 1 * v 2 * v 3)) +
       u 1 * (a 0 * a 2 * a 3 + δ * (v 0 * a 2 * a 3 + a 0 * v 2 * a 3 + a 0 * a 2 * v 3) +
              δ ^ 2 * (a 0 * v 2 * v 3 + v 0 * a 2 * v 3 + v 0 * v 2 * a 3) + δ ^ 3 * (v 0 * v 2 * v 3)) +
       u 2 * (a 0 * a 1 * a 3 + δ * (v 0 * a 1 * a 3 + a 0 * v 1 * a 3 + a 0 * a 1 * v 3) +
              δ ^ 2 * (a 0 * v 1 * v 3 + v 0 * a 1 * v 3 + v 0 * v 1 * a 3) + δ ^ 3 * (v 0 * v 1 * v 3)) +
       u 3 * (a 0 * a 1 * a 2 + δ * (v 0 * a 1 * a 2 + a 0 * v 1 * a 2 + a 0 * a 1 * v 2) +
              δ ^ 2 * (a 0 * v 1 * v 2 + v 0 * a 1 * v 2 + v 0 * v 1 * a 2) + δ ^ 3 * (v 0 * v 1 * v 2))) +
      (u 0 * u 1 * (a 2 * a 3) + u 0 * u 2 * (a 1 * a 3) + u 0 * u 3 * (a 1 * a 2) +
       u 1 * u 2 * (a 0 * a 3) + u 1 * u 3 * (a 0 * a 2) + u 2 * u 3 * (a 0 * a 1)) +
      (δ * (u 0 * u 1 * (a 2 * v 3 + v 2 * a 3) + u 0 * u 2 * (a 1 * v 3 + v 1 * a 3) +
            u 0 * u 3 * (a 1 * v 2 + v 1 * a 2) + u 1 * u 2 * (a 0 * v 3 + v 0 * a 3) +
            u 1 * u 3 * (a 0 * v 2 + v 0 * a 2) + u 2 * u 3 * (a 0 * v 1 + v 0 * a 1)) +
       δ ^ 2 * (u 0 * u 1 * (v 2 * v 3) + u 0 * u 2 * (v 1 * v 3) + u 0 * u 3 * (v 1 * v 2) +
                u 1 * u 2 * (v 0 * v 3) + u 1 * u 3 * (v 0 * v 2) + u 2 * u 3 * (v 0 * v 1)) +
       (u 0 * u 1 * u 2 * a 3 + u 0 * u 1 * u 3 * a 2 + u 0 * u 2 * u 3 * a 1 + u 1 * u 2 * u 3 * a 0) +
       δ * (u 0 * u 1 * u 2 * v 3 + u 0 * u 1 * u 3 * v 2 + u 0 * u 2 * u 3 * v 1 + u 1 * u 2 * u 3 * v 0) +
       u 0 * u 1 * u 2 * u 3) := by
  rw [Fin.prod_univ_four]
  ring

private lemma prod3_taylor (a v u : Fin 3 → ℝ) (δ : ℝ) :
    (∏ i : Fin 3, (a i + δ * v i + u i)) =
      (a 0 * a 1 * a 2 +
       δ * (v 0 * a 1 * a 2 + a 0 * v 1 * a 2 + a 0 * a 1 * v 2) +
       δ ^ 2 * (a 0 * v 1 * v 2 + v 0 * a 1 * v 2 + v 0 * v 1 * a 2) +
       δ ^ 3 * (v 0 * v 1 * v 2)) +
      (u 0 * (a 1 * a 2 + δ * (v 1 * a 2 + a 1 * v 2) + δ ^ 2 * (v 1 * v 2)) +
       u 1 * (a 0 * a 2 + δ * (v 0 * a 2 + a 0 * v 2) + δ ^ 2 * (v 0 * v 2)) +
       u 2 * (a 0 * a 1 + δ * (v 0 * a 1 + a 0 * v 1) + δ ^ 2 * (v 0 * v 1))) +
      (u 0 * u 1 * a 2 + u 0 * u 2 * a 1 + u 1 * u 2 * a 0) +
      (δ * (u 0 * u 1 * v 2 + u 0 * u 2 * v 1 + u 1 * u 2 * v 0) + u 0 * u 1 * u 2) := by
  rw [Fin.prod_univ_three]
  ring

private def perm3Tuple : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  | 3 => ![1, 2, 0] | 4 => ![2, 0, 1] | 5 => ![2, 1, 0]

private def perm4Fn (s : Fin 24) (r : Fin 4) : Fin 4 := perm4Val s r

private def sigma3Coord (r_del c_del : Fin 4) (p : Fin 6) (i : Fin 3) : Fin 4 × Fin 4 :=
  (r_del.succAbove i, c_del.succAbove (perm3Tuple p i))

private lemma perm_eq_fin24 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.permanent = ∑ s : Fin 24, ∏ i : Fin 4, M (perm4Fn s i) i := by
  unfold Matrix.permanent
  rw [← Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rfl

private lemma sigma3_eq_sum (M : Matrix (Fin 4) (Fin 4) ℝ) :
    sigma3 M = ∑ r_del : Fin 4, ∑ c_del : Fin 4, ∑ p : Fin 6,
      ∏ i : Fin 3, M (sigma3Coord r_del c_del p i).1 (sigma3Coord r_del c_del p i).2 := by
  unfold sigma3
  simp only [permanent_fin3, Matrix.submatrix_apply, Fin.sum_univ_six, Fin.prod_univ_three,
    sigma3Coord, perm3Tuple]
  refine Finset.sum_congr rfl fun r_del _ => Finset.sum_congr rfl fun c_del _ => ?_
  have hr : r_del.succAbove (0 : Fin 3) = r_del.succAbove 0 ∧
      r_del.succAbove (1 : Fin 3) = r_del.succAbove 1 ∧
      r_del.succAbove (2 : Fin 3) = r_del.succAbove 2 := ⟨rfl, rfl, rfl⟩
  dsimp

private def p4Int (a v : Fin 4 → ℤ) : Fin 5 → ℤ
  | 0 => a 0 * a 1 * a 2 * a 3
  | 1 => v 0 * a 1 * a 2 * a 3 + a 0 * v 1 * a 2 * a 3 + a 0 * a 1 * v 2 * a 3 + a 0 * a 1 * a 2 * v 3
  | 2 => v 0 * v 1 * a 2 * a 3 + v 0 * a 1 * v 2 * a 3 + v 0 * a 1 * a 2 * v 3 +
         a 0 * v 1 * v 2 * a 3 + a 0 * v 1 * a 2 * v 3 + a 0 * a 1 * v 2 * v 3
  | 3 => a 0 * v 1 * v 2 * v 3 + v 0 * a 1 * v 2 * v 3 + v 0 * v 1 * a 2 * v 3 + v 0 * v 1 * v 2 * a 3
  | 4 => v 0 * v 1 * v 2 * v 3

private def l4Int (a v e : Fin 4 → ℤ) : Fin 4 → ℤ
  | 0 => e 0 * (a 1 * a 2 * a 3) + e 1 * (a 0 * a 2 * a 3) +
         e 2 * (a 0 * a 1 * a 3) + e 3 * (a 0 * a 1 * a 2)
  | 1 => e 0 * (v 1 * a 2 * a 3 + a 1 * v 2 * a 3 + a 1 * a 2 * v 3) +
         e 1 * (v 0 * a 2 * a 3 + a 0 * v 2 * a 3 + a 0 * a 2 * v 3) +
         e 2 * (v 0 * a 1 * a 3 + a 0 * v 1 * a 3 + a 0 * a 1 * v 3) +
         e 3 * (v 0 * a 1 * a 2 + a 0 * v 1 * a 2 + a 0 * a 1 * v 2)
  | 2 => e 0 * (a 1 * v 2 * v 3 + v 1 * a 2 * v 3 + v 1 * v 2 * a 3) +
         e 1 * (a 0 * v 2 * v 3 + v 0 * a 2 * v 3 + v 0 * v 2 * a 3) +
         e 2 * (a 0 * v 1 * v 3 + v 0 * a 1 * v 3 + v 0 * v 1 * a 3) +
         e 3 * (a 0 * v 1 * v 2 + v 0 * a 1 * v 2 + v 0 * v 1 * a 2)
  | 3 => e 0 * (v 1 * v 2 * v 3) + e 1 * (v 0 * v 2 * v 3) +
         e 2 * (v 0 * v 1 * v 3) + e 3 * (v 0 * v 1 * v 2)

private def q4SymInt (a e1 e2 : Fin 4 → ℤ) : ℤ :=
  (e1 0 * e2 1 + e2 0 * e1 1) * (a 2 * a 3) + (e1 0 * e2 2 + e2 0 * e1 2) * (a 1 * a 3) +
  (e1 0 * e2 3 + e2 0 * e1 3) * (a 1 * a 2) + (e1 1 * e2 2 + e2 1 * e1 2) * (a 0 * a 3) +
  (e1 1 * e2 3 + e2 1 * e1 3) * (a 0 * a 2) + (e1 2 * e2 3 + e2 2 * e1 3) * (a 0 * a 1)

private def p3Int (a v : Fin 3 → ℤ) : Fin 4 → ℤ
  | 0 => a 0 * a 1 * a 2
  | 1 => v 0 * a 1 * a 2 + a 0 * v 1 * a 2 + a 0 * a 1 * v 2
  | 2 => a 0 * v 1 * v 2 + v 0 * a 1 * v 2 + v 0 * v 1 * a 2
  | 3 => v 0 * v 1 * v 2

private def l3Int (a v e : Fin 3 → ℤ) : Fin 3 → ℤ
  | 0 => e 0 * (a 1 * a 2) + e 1 * (a 0 * a 2) + e 2 * (a 0 * a 1)
  | 1 => e 0 * (v 1 * a 2 + a 1 * v 2) + e 1 * (v 0 * a 2 + a 0 * v 2) +
         e 2 * (v 0 * a 1 + a 0 * v 1)
  | 2 => e 0 * (v 1 * v 2) + e 1 * (v 0 * v 2) + e 2 * (v 0 * v 1)

private def q3SymInt (a e1 e2 : Fin 3 → ℤ) : ℤ :=
  (e1 0 * e2 1 + e2 0 * e1 1) * a 2 + (e1 0 * e2 2 + e2 0 * e1 2) * a 1 +
  (e1 1 * e2 2 + e2 1 * e1 2) * a 0

private def b0CoeffInt (m : Fin 5) : ℤ :=
  2 * (∑ s : Fin 24, p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) m) -
  (if h : m.1 < 4 then
    ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
      p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) ⟨m.1, h⟩
  else 0)

private def b1CoeffInt (k : Fin 8) (m : Fin 4) : ℤ :=
  2 * (∑ s : Fin 24, l4Int (fun i => fcA0Int (perm4Fn s i) i)
    (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) m) -
  (if h : m.1 < 3 then
    ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
      l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) ⟨m.1, h⟩
  else 0)

private def b2SymInt (k1 k2 : Fin 8) : ℤ :=
  2 * (∑ s : Fin 24, q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
    (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i)) -
  (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
    q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
      (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
      (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2))

private def rC21Int : ℤ :=
  2 * (∑ s : Fin 24,
    let a := fun i => fcA0Int (perm4Fn s i) i
    let v := fun i => fcVInt (perm4Fn s i) i
    |a 2 * v 3 + v 2 * a 3| + |a 1 * v 3 + v 1 * a 3| + |a 1 * v 2 + v 1 * a 2| +
    |a 0 * v 3 + v 0 * a 3| + |a 0 * v 2 + v 0 * a 2| + |a 0 * v 1 + v 0 * a 1|) +
  (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
    let v := fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2
    |v 2| + |v 1| + |v 0|)

private def rC22Int : ℤ :=
  2 * (∑ s : Fin 24,
    let v := fun i => fcVInt (perm4Fn s i) i
    |v 2 * v 3| + |v 1 * v 3| + |v 1 * v 2| + |v 0 * v 3| + |v 0 * v 2| + |v 0 * v 1|)

private def rC30Int : ℤ :=
  2 * (∑ s : Fin 24,
    let a := fun i => fcA0Int (perm4Fn s i) i
    |a 3| + |a 2| + |a 1| + |a 0|) +
  (∑ _r : Fin 4, ∑ _c : Fin 4, ∑ _p : Fin 6, (1 : ℤ))

private def rC31Int : ℤ :=
  2 * (∑ s : Fin 24,
    let v := fun i => fcVInt (perm4Fn s i) i
    |v 3| + |v 2| + |v 1| + |v 0|)

private def rC40Int : ℤ :=
  2 * (∑ _s : Fin 24, (1 : ℤ))

private lemma b0CoeffInt_vals :
    b0CoeffInt 0 = 0 ∧ b0CoeffInt 1 = 0 ∧ b0CoeffInt 2 = 20480 ∧
      b0CoeffInt 3 = 0 ∧ b0CoeffInt 4 = 16384 := by
  decide

private lemma b1CoeffInt_vals :
    (∀ k : Fin 8, b1CoeffInt k 0 = 256 ∧ b1CoeffInt k 2 = -15360 ∧
      (b1CoeffInt k 1 = 2048 ∨ b1CoeffInt k 1 = -2048) ∧
      (b1CoeffInt k 3 = -8192 ∨ b1CoeffInt k 3 = 8192)) := by
  decide

private lemma b2SymInt_ge : ∀ k1 k2 : Fin 8, -1920 ≤ b2SymInt k1 k2 := by
  decide

private lemma rem_ints_vals :
    rC21Int = 4224 ∧ rC22Int = 5120 ∧ rC30Int = 480 ∧ rC31Int = 768 ∧ rC40Int = 48 := by
  decide

private lemma abs_sum3_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  linarith_helper_sum3 x y z
where
  linarith_helper_sum3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
    by linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_sum4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_sum3_le a b c]

private lemma abs_sum5_le (a b c d e : ℝ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_sum4_le a b c d]

private lemma abs_sum6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_sum5_le a b c d e]

private lemma abs_rem4_le {a v u : Fin 4 → ℝ} {δ z : ℝ} (hz : 0 ≤ z)
    (hu : ∀ i, |u i| ≤ z) :
    |δ * (u 0 * u 1 * (a 2 * v 3 + v 2 * a 3) + u 0 * u 2 * (a 1 * v 3 + v 1 * a 3) +
          u 0 * u 3 * (a 1 * v 2 + v 1 * a 2) + u 1 * u 2 * (a 0 * v 3 + v 0 * a 3) +
          u 1 * u 3 * (a 0 * v 2 + v 0 * a 2) + u 2 * u 3 * (a 0 * v 1 + v 0 * a 1)) +
     δ ^ 2 * (u 0 * u 1 * (v 2 * v 3) + u 0 * u 2 * (v 1 * v 3) + u 0 * u 3 * (v 1 * v 2) +
              u 1 * u 2 * (v 0 * v 3) + u 1 * u 3 * (v 0 * v 2) + u 2 * u 3 * (v 0 * v 1)) +
     (u 0 * u 1 * u 2 * a 3 + u 0 * u 1 * u 3 * a 2 + u 0 * u 2 * u 3 * a 1 + u 1 * u 2 * u 3 * a 0) +
     δ * (u 0 * u 1 * u 2 * v 3 + u 0 * u 1 * u 3 * v 2 + u 0 * u 2 * u 3 * v 1 + u 1 * u 2 * u 3 * v 0) +
     u 0 * u 1 * u 2 * u 3| ≤
    |δ| * z ^ 2 * (|a 2 * v 3 + v 2 * a 3| + |a 1 * v 3 + v 1 * a 3| + |a 1 * v 2 + v 1 * a 2| +
      |a 0 * v 3 + v 0 * a 3| + |a 0 * v 2 + v 0 * a 2| + |a 0 * v 1 + v 0 * a 1|) +
    δ ^ 2 * z ^ 2 * (|v 2 * v 3| + |v 1 * v 3| + |v 1 * v 2| + |v 0 * v 3| + |v 0 * v 2| + |v 0 * v 1|) +
    z ^ 3 * (|a 3| + |a 2| + |a 1| + |a 0|) +
    |δ| * z ^ 3 * (|v 3| + |v 2| + |v 1| + |v 0|) + z ^ 4 := by
  have h2 : ∀ i j : Fin 4, |u i * u j| ≤ z ^ 2 := fun i j => by
    rw [abs_mul]; nlinarith [hu i, hu j, abs_nonneg (u i), abs_nonneg (u j)]
  have h3 : ∀ i j k : Fin 4, |u i * u j * u k| ≤ z ^ 3 := fun i j k => by
    rw [abs_mul, abs_mul]
    have hij : |u i| * |u j| ≤ z ^ 2 := by nlinarith [hu i, hu j, abs_nonneg (u i), abs_nonneg (u j)]
    nlinarith [hu k, abs_nonneg (u k)]
  have h4 : |u 0 * u 1 * u 2 * u 3| ≤ z ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h012 : |u 0| * |u 1| * |u 2| ≤ z ^ 3 := by
      have := h3 0 1 2; rwa [abs_mul, abs_mul] at this
    have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz 3
    exact (mul_le_mul h012 (hu 3) (abs_nonneg (u 3)) hz3).trans_eq (by ring)
  have h2_c : ∀ i j : Fin 4, ∀ c : ℝ, |u i * u j * c| ≤ z ^ 2 * |c| := fun i j c => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 i j) (abs_nonneg c)
  have h3_c : ∀ i j k : Fin 4, ∀ c : ℝ, |u i * u j * u k * c| ≤ z ^ 3 * |c| := fun i j k c => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h3 i j k) (abs_nonneg c)
  have htop := abs_sum5_le
    (δ * (u 0 * u 1 * (a 2 * v 3 + v 2 * a 3) + u 0 * u 2 * (a 1 * v 3 + v 1 * a 3) +
          u 0 * u 3 * (a 1 * v 2 + v 1 * a 2) + u 1 * u 2 * (a 0 * v 3 + v 0 * a 3) +
          u 1 * u 3 * (a 0 * v 2 + v 0 * a 2) + u 2 * u 3 * (a 0 * v 1 + v 0 * a 1)))
    (δ ^ 2 * (u 0 * u 1 * (v 2 * v 3) + u 0 * u 2 * (v 1 * v 3) + u 0 * u 3 * (v 1 * v 2) +
              u 1 * u 2 * (v 0 * v 3) + u 1 * u 3 * (v 0 * v 2) + u 2 * u 3 * (v 0 * v 1)))
    (u 0 * u 1 * u 2 * a 3 + u 0 * u 1 * u 3 * a 2 + u 0 * u 2 * u 3 * a 1 + u 1 * u 2 * u 3 * a 0)
    (δ * (u 0 * u 1 * u 2 * v 3 + u 0 * u 1 * u 3 * v 2 + u 0 * u 2 * u 3 * v 1 + u 1 * u 2 * u 3 * v 0))
    (u 0 * u 1 * u 2 * u 3)
  have hA : |u 0 * u 1 * (a 2 * v 3 + v 2 * a 3) + u 0 * u 2 * (a 1 * v 3 + v 1 * a 3) +
      u 0 * u 3 * (a 1 * v 2 + v 1 * a 2) + u 1 * u 2 * (a 0 * v 3 + v 0 * a 3) +
      u 1 * u 3 * (a 0 * v 2 + v 0 * a 2) + u 2 * u 3 * (a 0 * v 1 + v 0 * a 1)| ≤
      z ^ 2 * (|a 2 * v 3 + v 2 * a 3| + |a 1 * v 3 + v 1 * a 3| + |a 1 * v 2 + v 1 * a 2| +
        |a 0 * v 3 + v 0 * a 3| + |a 0 * v 2 + v 0 * a 2| + |a 0 * v 1 + v 0 * a 1|) := by
    have h6 := abs_sum6_le
      (u 0 * u 1 * (a 2 * v 3 + v 2 * a 3)) (u 0 * u 2 * (a 1 * v 3 + v 1 * a 3))
      (u 0 * u 3 * (a 1 * v 2 + v 1 * a 2)) (u 1 * u 2 * (a 0 * v 3 + v 0 * a 3))
      (u 1 * u 3 * (a 0 * v 2 + v 0 * a 2)) (u 2 * u 3 * (a 0 * v 1 + v 0 * a 1))
    linarith [h2_c 0 1 (a 2 * v 3 + v 2 * a 3), h2_c 0 2 (a 1 * v 3 + v 1 * a 3),
      h2_c 0 3 (a 1 * v 2 + v 1 * a 2), h2_c 1 2 (a 0 * v 3 + v 0 * a 3),
      h2_c 1 3 (a 0 * v 2 + v 0 * a 2), h2_c 2 3 (a 0 * v 1 + v 0 * a 1)]
  have hB : |u 0 * u 1 * (v 2 * v 3) + u 0 * u 2 * (v 1 * v 3) + u 0 * u 3 * (v 1 * v 2) +
      u 1 * u 2 * (v 0 * v 3) + u 1 * u 3 * (v 0 * v 2) + u 2 * u 3 * (v 0 * v 1)| ≤
      z ^ 2 * (|v 2 * v 3| + |v 1 * v 3| + |v 1 * v 2| + |v 0 * v 3| + |v 0 * v 2| + |v 0 * v 1|) := by
    have h6 := abs_sum6_le
      (u 0 * u 1 * (v 2 * v 3)) (u 0 * u 2 * (v 1 * v 3)) (u 0 * u 3 * (v 1 * v 2))
      (u 1 * u 2 * (v 0 * v 3)) (u 1 * u 3 * (v 0 * v 2)) (u 2 * u 3 * (v 0 * v 1))
    linarith [h2_c 0 1 (v 2 * v 3), h2_c 0 2 (v 1 * v 3), h2_c 0 3 (v 1 * v 2),
      h2_c 1 2 (v 0 * v 3), h2_c 1 3 (v 0 * v 2), h2_c 2 3 (v 0 * v 1)]
  have hC : |u 0 * u 1 * u 2 * a 3 + u 0 * u 1 * u 3 * a 2 + u 0 * u 2 * u 3 * a 1 + u 1 * u 2 * u 3 * a 0| ≤
      z ^ 3 * (|a 3| + |a 2| + |a 1| + |a 0|) := by
    have h4' := abs_sum4_le (u 0 * u 1 * u 2 * a 3) (u 0 * u 1 * u 3 * a 2)
      (u 0 * u 2 * u 3 * a 1) (u 1 * u 2 * u 3 * a 0)
    linarith [h3_c 0 1 2 (a 3), h3_c 0 1 3 (a 2), h3_c 0 2 3 (a 1), h3_c 1 2 3 (a 0)]
  have hD : |u 0 * u 1 * u 2 * v 3 + u 0 * u 1 * u 3 * v 2 + u 0 * u 2 * u 3 * v 1 + u 1 * u 2 * u 3 * v 0| ≤
      z ^ 3 * (|v 3| + |v 2| + |v 1| + |v 0|) := by
    have h4' := abs_sum4_le (u 0 * u 1 * u 2 * v 3) (u 0 * u 1 * u 3 * v 2)
      (u 0 * u 2 * u 3 * v 1) (u 1 * u 2 * u 3 * v 0)
    linarith [h3_c 0 1 2 (v 3), h3_c 0 1 3 (v 2), h3_c 0 2 3 (v 1), h3_c 1 2 3 (v 0)]
  rw [abs_mul, abs_mul (δ ^ 2), abs_mul δ, abs_sq] at htop
  have h1 := mul_le_mul_of_nonneg_left hA (abs_nonneg δ)
  have h2' := mul_le_mul_of_nonneg_left hB (sq_nonneg δ)
  have h3' := mul_le_mul_of_nonneg_left hD (abs_nonneg δ)
  linarith

private lemma abs_rem3_le {v u : Fin 3 → ℝ} {δ z : ℝ} (hz : 0 ≤ z)
    (hu : ∀ i, |u i| ≤ z) :
    |δ * (u 0 * u 1 * v 2 + u 0 * u 2 * v 1 + u 1 * u 2 * v 0) + u 0 * u 1 * u 2| ≤
      |δ| * z ^ 2 * (|v 2| + |v 1| + |v 0|) + z ^ 3 := by
  have h2 : ∀ i j : Fin 3, |u i * u j| ≤ z ^ 2 := fun i j => by
    rw [abs_mul]; nlinarith [hu i, hu j, abs_nonneg (u i), abs_nonneg (u j)]
  have h2_c : ∀ i j : Fin 3, ∀ c : ℝ, |u i * u j * c| ≤ z ^ 2 * |c| := fun i j c => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 i j) (abs_nonneg c)
  have h3 : |u 0 * u 1 * u 2| ≤ z ^ 3 := by
    rw [abs_mul, abs_mul]
    have h01 : |u 0| * |u 1| ≤ z ^ 2 := by nlinarith [hu 0, hu 1, abs_nonneg (u 0), abs_nonneg (u 1)]
    nlinarith [hu 2, abs_nonneg (u 2)]
  have h3s := abs_sum3_le (u 0 * u 1 * v 2) (u 0 * u 2 * v 1) (u 1 * u 2 * v 0)
  have h1 : |u 0 * u 1 * v 2 + u 0 * u 2 * v 1 + u 1 * u 2 * v 0| ≤
      z ^ 2 * (|v 2| + |v 1| + |v 0|) := by
    linarith [h2_c 0 1 (v 2), h2_c 0 2 (v 1), h2_c 1 2 (v 0)]
  have htop := abs_add_le (δ * (u 0 * u 1 * v 2 + u 0 * u 2 * v 1 + u 1 * u 2 * v 0)) (u 0 * u 1 * u 2)
  rw [abs_mul] at htop
  have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
  linarith

private lemma two_mul_sum_mul_sum {n : ℕ} (z x y : Fin n → ℝ) :
    2 * ((∑ k : Fin n, z k * x k) * (∑ k : Fin n, z k * y k)) =
      ∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k1 * y k2 + x k2 * y k1) := by
  have h1 : (∑ k : Fin n, z k * x k) * (∑ k : Fin n, z k * y k) =
      ∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k1 * y k2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    ring
  have h2 : (∑ k : Fin n, z k * x k) * (∑ k : Fin n, z k * y k) =
      ∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k2 * y k1) := by
    rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    ring
  have h2' : (∑ k : Fin n, z k * x k) * (∑ k : Fin n, z k * y k) =
      ∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k2 * y k1) := by
    rw [h2, Finset.sum_comm]
  calc 2 * ((∑ k : Fin n, z k * x k) * (∑ k : Fin n, z k * y k))
      = (∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k1 * y k2)) +
        (∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k2 * y k1)) := by
        rw [← h1, ← h2']; ring
    _ = ∑ k1 : Fin n, ∑ k2 : Fin n, z k1 * z k2 * (x k1 * y k2 + x k2 * y k1) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => by ring

private lemma prod4_lin_sum (zFn : Fin 8 → ℝ) (e : Fin 8 → Fin 4 → ℝ) (c : Fin 4 → ℝ) :
    ((∑ k : Fin 8, zFn k * e k 0) * c 0 + (∑ k : Fin 8, zFn k * e k 1) * c 1 +
     (∑ k : Fin 8, zFn k * e k 2) * c 2 + (∑ k : Fin 8, zFn k * e k 3) * c 3) =
    ∑ k : Fin 8, zFn k * (e k 0 * c 0 + e k 1 * c 1 + e k 2 * c 2 + e k 3 * c 3) := by
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma prod3_lin_sum (zFn : Fin 8 → ℝ) (e : Fin 8 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    ((∑ k : Fin 8, zFn k * e k 0) * c 0 + (∑ k : Fin 8, zFn k * e k 1) * c 1 +
     (∑ k : Fin 8, zFn k * e k 2) * c 2) =
    ∑ k : Fin 8, zFn k * (e k 0 * c 0 + e k 1 * c 1 + e k 2 * c 2) := by
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma prod4_quad_sum (zFn : Fin 8 → ℝ) (e : Fin 8 → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    ((∑ k : Fin 8, zFn k * e k 0) * (∑ k : Fin 8, zFn k * e k 1) * (a 2 * a 3) +
     (∑ k : Fin 8, zFn k * e k 0) * (∑ k : Fin 8, zFn k * e k 2) * (a 1 * a 3) +
     (∑ k : Fin 8, zFn k * e k 0) * (∑ k : Fin 8, zFn k * e k 3) * (a 1 * a 2) +
     (∑ k : Fin 8, zFn k * e k 1) * (∑ k : Fin 8, zFn k * e k 2) * (a 0 * a 3) +
     (∑ k : Fin 8, zFn k * e k 1) * (∑ k : Fin 8, zFn k * e k 3) * (a 0 * a 2) +
     (∑ k : Fin 8, zFn k * e k 2) * (∑ k : Fin 8, zFn k * e k 3) * (a 0 * a 1)) =
    (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
      ((e k1 0 * e k2 1 + e k2 0 * e k1 1) * (a 2 * a 3) +
       (e k1 0 * e k2 2 + e k2 0 * e k1 2) * (a 1 * a 3) +
       (e k1 0 * e k2 3 + e k2 0 * e k1 3) * (a 1 * a 2) +
       (e k1 1 * e k2 2 + e k2 1 * e k1 2) * (a 0 * a 3) +
       (e k1 1 * e k2 3 + e k2 1 * e k1 3) * (a 0 * a 2) +
       (e k1 2 * e k2 3 + e k2 2 * e k1 3) * (a 0 * a 1)) := by
  have hp : ∀ (x y : Fin 8 → ℝ) (c : ℝ),
      (∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c =
      (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * ((x k1 * y k2 + x k2 * y k1) * c) := by
    intro x y c
    have h2 := two_mul_sum_mul_sum zFn x y
    have hmul : 2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c) =
        ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * ((x k1 * y k2 + x k2 * y k1) * c) := by
      have h1 : 2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c) =
          (2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k))) * c := by ring
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k2 _ => by ring
    linarith
  rw [hp _ _ (a 2 * a 3), hp _ _ (a 1 * a 3), hp _ _ (a 1 * a 2),
      hp _ _ (a 0 * a 3), hp _ _ (a 0 * a 2), hp _ _ (a 0 * a 1)]
  simp_rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_)
  ring

private lemma prod3_quad_sum (zFn : Fin 8 → ℝ) (e : Fin 8 → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    ((∑ k : Fin 8, zFn k * e k 0) * (∑ k : Fin 8, zFn k * e k 1) * a 2 +
     (∑ k : Fin 8, zFn k * e k 0) * (∑ k : Fin 8, zFn k * e k 2) * a 1 +
     (∑ k : Fin 8, zFn k * e k 1) * (∑ k : Fin 8, zFn k * e k 2) * a 0) =
    (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
      ((e k1 0 * e k2 1 + e k2 0 * e k1 1) * a 2 +
       (e k1 0 * e k2 2 + e k2 0 * e k1 2) * a 1 +
       (e k1 1 * e k2 2 + e k2 1 * e k1 2) * a 0) := by
  have hp : ∀ (x y : Fin 8 → ℝ) (c : ℝ),
      (∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c =
      (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * ((x k1 * y k2 + x k2 * y k1) * c) := by
    intro x y c
    have h2 := two_mul_sum_mul_sum zFn x y
    have hmul : 2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c) =
        ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * ((x k1 * y k2 + x k2 * y k1) * c) := by
      have h1 : 2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k) * c) =
          (2 * ((∑ k : Fin 8, zFn k * x k) * (∑ k : Fin 8, zFn k * y k))) * c := by ring
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k2 _ => by ring
    linarith
  rw [hp _ _ (a 2), hp _ _ (a 1), hp _ _ (a 0)]
  simp_rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_)
  ring

private noncomputable def fcUMat (zFn : Fin 8 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∑ k : Fin 8, zFn k * (fcEInt k i j : ℝ)

private noncomputable def rem4Fn (zFn : Fin 8 → ℝ) (δ : ℝ) (s : Fin 24) : ℝ :=
  let a := fun i => (fcA0Int (perm4Fn s i) i : ℝ)
  let v := fun i => (fcVInt (perm4Fn s i) i : ℝ)
  let u := fun i => fcUMat zFn (perm4Fn s i) i
  δ * (u 0 * u 1 * (a 2 * v 3 + v 2 * a 3) + u 0 * u 2 * (a 1 * v 3 + v 1 * a 3) +
        u 0 * u 3 * (a 1 * v 2 + v 1 * a 2) + u 1 * u 2 * (a 0 * v 3 + v 0 * a 3) +
        u 1 * u 3 * (a 0 * v 2 + v 0 * a 2) + u 2 * u 3 * (a 0 * v 1 + v 0 * a 1)) +
   δ ^ 2 * (u 0 * u 1 * (v 2 * v 3) + u 0 * u 2 * (v 1 * v 3) + u 0 * u 3 * (v 1 * v 2) +
            u 1 * u 2 * (v 0 * v 3) + u 1 * u 3 * (v 0 * v 2) + u 2 * u 3 * (v 0 * v 1)) +
   (u 0 * u 1 * u 2 * a 3 + u 0 * u 1 * u 3 * a 2 + u 0 * u 2 * u 3 * a 1 + u 1 * u 2 * u 3 * a 0) +
   δ * (u 0 * u 1 * u 2 * v 3 + u 0 * u 1 * u 3 * v 2 + u 0 * u 2 * u 3 * v 1 + u 1 * u 2 * u 3 * v 0) +
   u 0 * u 1 * u 2 * u 3

private noncomputable def rem3Fn (zFn : Fin 8 → ℝ) (δ : ℝ) (r c : Fin 4) (p : Fin 6) : ℝ :=
  let v := fun i => (fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ)
  let u := fun i => fcUMat zFn (sigma3Coord r c p i).1 (sigma3Coord r c p i).2
  δ * (u 0 * u 1 * v 2 + u 0 * u 2 * v 1 + u 1 * u 2 * v 0) + u 0 * u 1 * u 2

private lemma prod4_term_expand (zFn : Fin 8 → ℝ) (δ : ℝ) (s : Fin 24) :
    (∏ i : Fin 4, ((fcA0Int (perm4Fn s i) i : ℝ) + δ * (fcVInt (perm4Fn s i) i : ℝ) +
      fcUMat zFn (perm4Fn s i) i)) =
    ((p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 0 : ℝ) +
     δ * (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 1 : ℝ) +
     δ ^ 2 * (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 2 : ℝ) +
     δ ^ 3 * (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 3 : ℝ) +
     δ ^ 4 * (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 4 : ℝ)) +
    (∑ k : Fin 8, zFn k * (
      (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 0 : ℝ) +
      δ * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 1 : ℝ) +
      δ ^ 2 * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 2 : ℝ) +
      δ ^ 3 * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 3 : ℝ))) +
    ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
      (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
        (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ)) +
    rem4Fn zFn δ s := by
  let a := fun i => (fcA0Int (perm4Fn s i) i : ℝ)
  let v := fun i => (fcVInt (perm4Fn s i) i : ℝ)
  let e : Fin 8 → Fin 4 → ℝ := fun k i => (fcEInt k (perm4Fn s i) i : ℝ)
  rw [prod4_taylor]
  have hlin := prod4_lin_sum zFn e
    (fun i => match i with
      | 0 => a 1 * a 2 * a 3 + δ * (v 1 * a 2 * a 3 + a 1 * v 2 * a 3 + a 1 * a 2 * v 3) +
          δ ^ 2 * (a 1 * v 2 * v 3 + v 1 * a 2 * v 3 + v 1 * v 2 * a 3) + δ ^ 3 * (v 1 * v 2 * v 3)
      | 1 => a 0 * a 2 * a 3 + δ * (v 0 * a 2 * a 3 + a 0 * v 2 * a 3 + a 0 * a 2 * v 3) +
          δ ^ 2 * (a 0 * v 2 * v 3 + v 0 * a 2 * v 3 + v 0 * v 2 * a 3) + δ ^ 3 * (v 0 * v 2 * v 3)
      | 2 => a 0 * a 1 * a 3 + δ * (v 0 * a 1 * a 3 + a 0 * v 1 * a 3 + a 0 * a 1 * v 3) +
          δ ^ 2 * (a 0 * v 1 * v 3 + v 0 * a 1 * v 3 + v 0 * v 1 * a 3) + δ ^ 3 * (v 0 * v 1 * v 3)
      | 3 => a 0 * a 1 * a 2 + δ * (v 0 * a 1 * a 2 + a 0 * v 1 * a 2 + a 0 * a 1 * v 2) +
          δ ^ 2 * (a 0 * v 1 * v 2 + v 0 * a 1 * v 2 + v 0 * v 1 * a 2) + δ ^ 3 * (v 0 * v 1 * v 2))
  have hquad := prod4_quad_sum zFn e a
  simp only [fcUMat, Matrix.of_apply] at hlin hquad ⊢
  rw [hlin, hquad]
  simp only [p4Int, l4Int, q4SymInt, Int.cast_add, Int.cast_mul, rem4Fn]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
  · dsimp only [a, v]
  · refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [a, v, e]; ring
  · refine congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_)
    dsimp only [a, e]

private lemma prod3_term_expand (zFn : Fin 8 → ℝ) (δ : ℝ) (r c : Fin 4) (p : Fin 6) :
    (∏ i : Fin 3, ((fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ) +
      δ * (fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ) +
      fcUMat zFn (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)) =
    ((p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ) +
     δ * (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ) +
     δ ^ 2 * (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ) +
     δ ^ 3 * (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 3 : ℝ)) +
    (∑ k : Fin 8, zFn k * (
      (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ) +
      δ * (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ) +
      δ ^ 2 * (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ))) +
    ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
      (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
        (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ)) +
    rem3Fn zFn δ r c p := by
  let a := fun i => (fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ)
  let v := fun i => (fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ)
  let e : Fin 8 → Fin 3 → ℝ := fun k i => (fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ)
  rw [prod3_taylor]
  have hlin := prod3_lin_sum zFn e
    (fun i => match i with
      | 0 => a 1 * a 2 + δ * (v 1 * a 2 + a 1 * v 2) + δ ^ 2 * (v 1 * v 2)
      | 1 => a 0 * a 2 + δ * (v 0 * a 2 + a 0 * v 2) + δ ^ 2 * (v 0 * v 2)
      | 2 => a 0 * a 1 + δ * (v 0 * a 1 + a 0 * v 1) + δ ^ 2 * (v 0 * v 1))
  have hquad := prod3_quad_sum zFn e a
  simp only [fcUMat, Matrix.of_apply] at hlin hquad ⊢
  rw [hlin, hquad]
  simp only [p3Int, l3Int, q3SymInt, Int.cast_add, Int.cast_mul, rem3Fn]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
  · dsimp only [a, v]
  · refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [a, v, e]; ring
  · refine congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_)
    dsimp only [a, e]

private lemma bernA2_2048_expand {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    2048 * bernA2 A =
      (20480 * (fcDelta A) ^ 2 + 16384 * (fcDelta A) ^ 4) +
      (∑ k : Fin 8, fcZVec A k * ((b1CoeffInt k 0 : ℝ) + fcDelta A * (b1CoeffInt k 1 : ℝ) +
        (fcDelta A) ^ 2 * (b1CoeffInt k 2 : ℝ) + (fcDelta A) ^ 3 * (b1CoeffInt k 3 : ℝ))) +
      (1 / 2 : ℝ) * (∑ k1 : Fin 8, ∑ k2 : Fin 8, fcZVec A k1 * fcZVec A k2 * (b2SymInt k1 k2 : ℝ)) +
      (2 * ∑ s : Fin 24, rem4Fn (fcZVec A) (fcDelta A) s -
        ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, rem3Fn (fcZVec A) (fcDelta A) r c p) := by
  set δ := fcDelta A
  set zFn := fcZVec A
  have hA8 : ∀ i j : Fin 4, 8 * A i j = (fcA0Int i j : ℝ) + δ * (fcVInt i j : ℝ) + fcUMat zFn i j := by
    intro i j
    have hdec := congr_fun (congr_fun (fourCycle_decompose hA) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      fcEMat, Matrix.of_apply] at hdec
    rw [fcA0Int_eq i j, fcVInt_eq i j] at hdec
    have hsum : (∑ k : Fin 8, zFn k * ((fcEInt k i j : ℝ) / 8)) = fcUMat zFn i j / 8 := by
      simp only [fcUMat, Matrix.of_apply, div_eq_mul_inv]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [hdec, hsum]
    ring
  have hperm_scale : 8 ^ 4 * A.permanent = ∑ s : Fin 24, ∏ i : Fin 4,
      ((fcA0Int (perm4Fn s i) i : ℝ) + δ * (fcVInt (perm4Fn s i) i : ℝ) + fcUMat zFn (perm4Fn s i) i) := by
    rw [perm_eq_fin24, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h84 : (8 : ℝ) ^ 4 = ∏ _i : Fin 4, (8 : ℝ) := by simp
    rw [h84, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => hA8 _ _
  have hsig3_scale : 8 ^ 3 * sigma3 A = ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, ∏ i : Fin 3,
      ((fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ) +
        δ * (fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ) +
        fcUMat zFn (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) := by
    rw [sigma3_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h83 : (8 : ℝ) ^ 3 = ∏ _i : Fin 3, (8 : ℝ) := by simp
    rw [h83, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => hA8 _ _
  have hperm_exp : 8 ^ 4 * A.permanent =
      ((∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 0 : ℝ)) +
       δ * (∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 1 : ℝ)) +
       δ ^ 2 * (∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 2 : ℝ)) +
       δ ^ 3 * (∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 3 : ℝ)) +
       δ ^ 4 * (∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) 4 : ℝ))) +
      (∑ k : Fin 8, zFn k * (
        (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 0 : ℝ)) +
        δ * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 1 : ℝ)) +
        δ ^ 2 * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 2 : ℝ)) +
        δ ^ 3 * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 3 : ℝ)))) +
      ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
          (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ))) +
      ∑ s : Fin 24, rem4Fn zFn δ s := by
    rw [hperm_scale]
    simp_rw [prod4_term_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap1 : (∑ s : Fin 24, ∑ k : Fin 8, zFn k *
        ((l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 0 : ℝ) +
         δ * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 1 : ℝ) +
         δ ^ 2 * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 2 : ℝ) +
         δ ^ 3 * (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 3 : ℝ))) =
        ∑ k : Fin 8, zFn k * (
          (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 0 : ℝ)) +
          δ * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 1 : ℝ)) +
          δ ^ 2 * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 2 : ℝ)) +
          δ ^ 3 * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) 3 : ℝ))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap2 : (∑ s : Fin 24, ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
          (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ)) =
        ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
          (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
            (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap1, hswap2]
  have hsig3_exp : 8 ^ 3 * sigma3 A =
      ((∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ)) +
       δ * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ)) +
       δ ^ 2 * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ)) +
       δ ^ 3 * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 3 : ℝ))) +
      (∑ k : Fin 8, zFn k * (
        (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ)) +
        δ * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ)) +
        δ ^ 2 * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ)))) +
      ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
          (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ))) +
      ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, rem3Fn zFn δ r c p := by
    rw [hsig3_scale]
    simp_rw [prod3_term_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap1 : (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, ∑ k : Fin 8, zFn k *
        ((l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ) +
         δ * (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ) +
         δ ^ 2 * (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ))) =
        ∑ k : Fin 8, zFn k * (
          (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 0 : ℝ)) +
          δ * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 1 : ℝ)) +
          δ ^ 2 * (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) 2 : ℝ))) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 6))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 8)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap2 : (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
          (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ)) =
        ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
          (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ)) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 6))) (t := (Finset.univ : Finset (Fin 8)))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 8)))]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hswap1, hswap2]
  have hb2048 : 2048 * bernA2 A = 2 * (8 ^ 4 * A.permanent) - 8 ^ 3 * sigma3 A := by
    unfold bernA2; ring
  obtain ⟨hb00, hb01, hb02, hb03, hb04⟩ := b0CoeffInt_vals
  have hb0_cast : ∀ m : Fin 5,
      2 * (∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) m : ℝ)) -
      (if h : m.1 < 4 then
        ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
          (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) ⟨m.1, h⟩ : ℝ) else 0) =
      (b0CoeffInt m : ℝ) := fun m => by
    unfold b0CoeffInt
    split_ifs <;> push_cast <;> rfl
  have hb1_cast : ∀ k : Fin 8, ∀ m : Fin 4,
      2 * (∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) (fun i => fcEInt k (perm4Fn s i) i) m : ℝ)) -
      (if h : m.1 < 3 then
        ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
          (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
            (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) ⟨m.1, h⟩ : ℝ) else 0) =
      (b1CoeffInt k m : ℝ) := fun k m => by
    unfold b1CoeffInt
    split_ifs <;> push_cast <;> rfl
  have hb2_cast : ∀ k1 k2 : Fin 8,
      2 * (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
        (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ)) -
      (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
        (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
          (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
          (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ)) =
      (b2SymInt k1 k2 : ℝ) := fun k1 k2 => by
    unfold b2SymInt; push_cast; rfl
  rw [hb2048, hperm_exp, hsig3_exp]
  let S4 : Fin 5 → ℝ := fun m =>
    ∑ s : Fin 24, (p4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i) m : ℝ)
  let S3 : Fin 4 → ℝ := fun m =>
    ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
      (p3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
        (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) m : ℝ)
  let L4 : Fin 8 → Fin 4 → ℝ := fun k m =>
    ∑ s : Fin 24, (l4Int (fun i => fcA0Int (perm4Fn s i) i) (fun i => fcVInt (perm4Fn s i) i)
      (fun i => fcEInt k (perm4Fn s i) i) m : ℝ)
  let L3 : Fin 8 → Fin 3 → ℝ := fun k m =>
    ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
      (l3Int (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
        (fun i => fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
        (fun i => fcEInt k (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) m : ℝ)
  have hc0 : 2 * S4 0 - S3 0 = 0 := by simpa [S4, S3, hb00] using hb0_cast 0
  have hc1 : 2 * S4 1 - S3 1 = 0 := by simpa [S4, S3, hb01] using hb0_cast 1
  have hc2 : 2 * S4 2 - S3 2 = 20480 := by
    have h := hb0_cast 2
    rw [hb02] at h
    simpa [S4, S3] using h
  have hc3 : 2 * S4 3 - S3 3 = 0 := by simpa [S4, S3, hb03] using hb0_cast 3
  have hc4 : 2 * S4 4 = 16384 := by
    have h := hb0_cast 4
    rw [hb04] at h
    simpa [S4] using h
  have hp : 2 * (S4 0 + δ * S4 1 + δ ^ 2 * S4 2 + δ ^ 3 * S4 3 + δ ^ 4 * S4 4) -
      (S3 0 + δ * S3 1 + δ ^ 2 * S3 2 + δ ^ 3 * S3 3) =
      20480 * δ ^ 2 + 16384 * δ ^ 4 := by
    calc 2 * (S4 0 + δ * S4 1 + δ ^ 2 * S4 2 + δ ^ 3 * S4 3 + δ ^ 4 * S4 4) -
          (S3 0 + δ * S3 1 + δ ^ 2 * S3 2 + δ ^ 3 * S3 3)
        = (2 * S4 0 - S3 0) + δ * (2 * S4 1 - S3 1) + δ ^ 2 * (2 * S4 2 - S3 2) +
          δ ^ 3 * (2 * S4 3 - S3 3) + δ ^ 4 * (2 * S4 4) := by ring
      _ = 0 + δ * 0 + δ ^ 2 * 20480 + δ ^ 3 * 0 + δ ^ 4 * 16384 := by
          rw [hc0, hc1, hc2, hc3, hc4]
      _ = 20480 * δ ^ 2 + 16384 * δ ^ 4 := by ring
  have hl : (2 * ∑ k : Fin 8, zFn k * (L4 k 0 + δ * L4 k 1 + δ ^ 2 * L4 k 2 + δ ^ 3 * L4 k 3) -
      ∑ k : Fin 8, zFn k * (L3 k 0 + δ * L3 k 1 + δ ^ 2 * L3 k 2)) =
      ∑ k : Fin 8, zFn k * ((b1CoeffInt k 0 : ℝ) + δ * (b1CoeffInt k 1 : ℝ) +
        δ ^ 2 * (b1CoeffInt k 2 : ℝ) + δ ^ 3 * (b1CoeffInt k 3 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk0 : 2 * L4 k 0 - L3 k 0 = (b1CoeffInt k 0 : ℝ) := by simpa [L4, L3] using hb1_cast k 0
    have hk1 : 2 * L4 k 1 - L3 k 1 = (b1CoeffInt k 1 : ℝ) := by simpa [L4, L3] using hb1_cast k 1
    have hk2 : 2 * L4 k 2 - L3 k 2 = (b1CoeffInt k 2 : ℝ) := by simpa [L4, L3] using hb1_cast k 2
    have hk3 : 2 * L4 k 3 = (b1CoeffInt k 3 : ℝ) := by simpa [L4] using hb1_cast k 3
    rw [← hk0, ← hk1, ← hk2, ← hk3]
    ring
  have hq : (2 * ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
      (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
        (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ))) -
      (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, (q3SymInt (fun i => fcA0Int (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
          (fun i => fcEInt k1 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) (fun i => fcEInt k2 (sigma3Coord r c p i).1 (sigma3Coord r c p i).2) : ℝ))) =
      (1 / 2 : ℝ) * (∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * (b2SymInt k1 k2 : ℝ)) := by
    have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
          (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ))) =
        (1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * (2 *
          ∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
            (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ)) := by
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
        (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
          (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ))) =
        (1 / 2 : ℝ) * (2 * ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 *
          (∑ s : Fin 24, (q4SymInt (fun i => fcA0Int (perm4Fn s i) i)
            (fun i => fcEInt k1 (perm4Fn s i) i) (fun i => fcEInt k2 (perm4Fn s i) i) : ℝ))) by ring]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => by ring
    rw [h2, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k1 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← mul_sub, ← hb2_cast k1 k2]
  linarith [hp, hl, hq]

private lemma rem2048_abs_le {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    |2 * ∑ s : Fin 24, rem4Fn (fcZVec A) (fcDelta A) s -
      ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, rem3Fn (fcZVec A) (fcDelta A) r c p| ≤
      |fcDelta A| * (8 * fcZSum A) ^ 2 * 4224 + (fcDelta A) ^ 2 * (8 * fcZSum A) ^ 2 * 5120 +
        (8 * fcZSum A) ^ 3 * 480 + |fcDelta A| * (8 * fcZSum A) ^ 3 * 768 +
        (8 * fcZSum A) ^ 4 * 48 := by
  set δ := fcDelta A
  set zFn := fcZVec A
  set z := fcZSum A
  have hzFn_nn : ∀ k : Fin 8, 0 ≤ zFn k := fun k => hA.nonneg _ _
  have hz_nn : 0 ≤ z := Finset.sum_nonneg fun k _ => hzFn_nn k
  have hz8 : 0 ≤ 8 * z := by linarith
  have hu_le : ∀ i j : Fin 4, |fcUMat zFn i j| ≤ 8 * z := by
    intro i j
    have h8 : ∀ k : Fin 8, |(fcEInt k i j : ℝ)| ≤ 8 := fun k => by
      have h := fcEMat_entry_abs_le_one k i j
      simp only [fcEMat, Matrix.of_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h
      linarith
    calc |∑ k : Fin 8, zFn k * (fcEInt k i j : ℝ)|
        ≤ ∑ k : Fin 8, |zFn k * (fcEInt k i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 8, zFn k * |(fcEInt k i j : ℝ)| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hzFn_nn k)]
      _ ≤ ∑ k : Fin 8, zFn k * 8 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h8 k) (hzFn_nn k)
      _ = 8 * z := by
          rw [← Finset.sum_mul]
          show (∑ k : Fin 8, zFn k) * 8 = 8 * z
          rw [show ∑ k : Fin 8, zFn k = z from rfl]; ring
  have hsum4 : |∑ s : Fin 24, rem4Fn zFn δ s| ≤ ∑ s : Fin 24, |rem4Fn zFn δ s| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum3 : |∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, rem3Fn zFn δ r c p| ≤
      ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, |rem3Fn zFn δ r c p| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  have h4_bd : ∑ s : Fin 24, |rem4Fn zFn δ s| ≤
      ∑ s : Fin 24,
        (|δ| * (8 * z) ^ 2 * ((|fcA0Int (perm4Fn s 2) 2 * fcVInt (perm4Fn s 3) 3 + fcVInt (perm4Fn s 2) 2 * fcA0Int (perm4Fn s 3) 3| : ℤ) +
          |(fcA0Int (perm4Fn s 1) 1 * fcVInt (perm4Fn s 3) 3 + fcVInt (perm4Fn s 1) 1 * fcA0Int (perm4Fn s 3) 3 : ℤ)| +
          |(fcA0Int (perm4Fn s 1) 1 * fcVInt (perm4Fn s 2) 2 + fcVInt (perm4Fn s 1) 1 * fcA0Int (perm4Fn s 2) 2 : ℤ)| +
          |(fcA0Int (perm4Fn s 0) 0 * fcVInt (perm4Fn s 3) 3 + fcVInt (perm4Fn s 0) 0 * fcA0Int (perm4Fn s 3) 3 : ℤ)| +
          |(fcA0Int (perm4Fn s 0) 0 * fcVInt (perm4Fn s 2) 2 + fcVInt (perm4Fn s 0) 0 * fcA0Int (perm4Fn s 2) 2 : ℤ)| +
          |(fcA0Int (perm4Fn s 0) 0 * fcVInt (perm4Fn s 1) 1 + fcVInt (perm4Fn s 0) 0 * fcA0Int (perm4Fn s 1) 1 : ℤ)| : ℝ) +
        δ ^ 2 * (8 * z) ^ 2 * ((|fcVInt (perm4Fn s 2) 2 * fcVInt (perm4Fn s 3) 3| : ℤ) +
          |fcVInt (perm4Fn s 1) 1 * fcVInt (perm4Fn s 3) 3| + |fcVInt (perm4Fn s 1) 1 * fcVInt (perm4Fn s 2) 2| +
          |fcVInt (perm4Fn s 0) 0 * fcVInt (perm4Fn s 3) 3| + |fcVInt (perm4Fn s 0) 0 * fcVInt (perm4Fn s 2) 2| +
          |fcVInt (perm4Fn s 0) 0 * fcVInt (perm4Fn s 1) 1| : ℝ) +
        (8 * z) ^ 3 * ((|fcA0Int (perm4Fn s 3) 3| : ℤ) + |fcA0Int (perm4Fn s 2) 2| +
          |fcA0Int (perm4Fn s 1) 1| + |fcA0Int (perm4Fn s 0) 0| : ℝ) +
        |δ| * (8 * z) ^ 3 * ((|fcVInt (perm4Fn s 3) 3| : ℤ) + |fcVInt (perm4Fn s 2) 2| +
          |fcVInt (perm4Fn s 1) 1| + |fcVInt (perm4Fn s 0) 0| : ℝ) +
        (8 * z) ^ 4) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hs := abs_rem4_le (a := fun i => (fcA0Int (perm4Fn s i) i : ℝ))
      (v := fun i => (fcVInt (perm4Fn s i) i : ℝ)) (u := fun i => fcUMat zFn (perm4Fn s i) i)
      (δ := δ) hz8 (fun i => hu_le _ _)
    push_cast
    exact hs
  have h3_bd : ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, |rem3Fn zFn δ r c p| ≤
      ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6,
        (|δ| * (8 * z) ^ 2 * ((|fcVInt (sigma3Coord r c p 2).1 (sigma3Coord r c p 2).2| : ℤ) +
          |fcVInt (sigma3Coord r c p 1).1 (sigma3Coord r c p 1).2| +
          |fcVInt (sigma3Coord r c p 0).1 (sigma3Coord r c p 0).2| : ℝ) +
        (8 * z) ^ 3) := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun p _ => ?_
    have hp := abs_rem3_le (v := fun i => (fcVInt (sigma3Coord r c p i).1 (sigma3Coord r c p i).2 : ℝ))
      (u := fun i => fcUMat zFn (sigma3Coord r c p i).1 (sigma3Coord r c p i).2)
      (δ := δ) hz8 (fun i => hu_le _ _)
    push_cast
    exact hp
  obtain ⟨hc21, hc22, hc30, hc31, hc40⟩ := rem_ints_vals
  have hcast21 : (rC21Int : ℝ) = 4224 := by exact_mod_cast hc21
  have hcast22 : (rC22Int : ℝ) = 5120 := by exact_mod_cast hc22
  have hcast30 : (rC30Int : ℝ) = 480 := by exact_mod_cast hc30
  have hcast31 : (rC31Int : ℝ) = 768 := by exact_mod_cast hc31
  have hcast40 : (rC40Int : ℝ) = 48 := by exact_mod_cast hc40
  have hcomb : 2 * ∑ s : Fin 24, |rem4Fn zFn δ s| + ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, |rem3Fn zFn δ r c p| ≤
      |δ| * (8 * z) ^ 2 * (rC21Int : ℝ) + δ ^ 2 * (8 * z) ^ 2 * (rC22Int : ℝ) +
      (8 * z) ^ 3 * (rC30Int : ℝ) + |δ| * (8 * z) ^ 3 * (rC31Int : ℝ) + (8 * z) ^ 4 * (rC40Int : ℝ) := by
    have hle := add_le_add (mul_le_mul_of_nonneg_left h4_bd (by norm_num : (0 : ℝ) ≤ 2)) h3_bd
    refine hle.trans_eq ?_
    simp only [rC21Int, rC22Int, rC30Int, rC31Int, rC40Int,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsum4_2 : |2 * ∑ s : Fin 24, rem4Fn zFn δ s| ≤ 2 * ∑ s : Fin 24, |rem4Fn zFn δ s| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hsum4 (by norm_num)
  have htri := (abs_sub _ _).trans (add_le_add hsum4_2 hsum3)
  rw [hcast21, hcast22, hcast30, hcast31, hcast40] at hcomb
  exact htri.trans hcomb

/-- **Lemma L6:** Exact local Taylor positivity around `stdFourCycleMidpoint` on
`0 ≤ fcZSum A ≤ 1 / 88` and `|fcDelta A| ≤ 1 / 5`. -/
theorem fourCycle_taylor_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hz_le : fcZSum A ≤ 1 / 88) (hd_le : |fcDelta A| ≤ 1 / 5) :
    0 ≤ bernA2 A ∧ (bernA2 A = 0 ↔ A = stdFourCycleMidpoint) := by
  set δ := fcDelta A
  set zFn := fcZVec A
  set z := fcZSum A
  have hzFn_nn : ∀ k : Fin 8, 0 ≤ zFn k := fun k => hA.nonneg _ _
  have hz_nn : 0 ≤ z := Finset.sum_nonneg fun k _ => hzFn_nn k
  have h2048_eq := bernA2_2048_expand hA
  have hb1_lb : ∑ k : Fin 8, zFn k * ((b1CoeffInt k 0 : ℝ) + δ * (b1CoeffInt k 1 : ℝ) +
      δ ^ 2 * (b1CoeffInt k 2 : ℝ) + δ ^ 3 * (b1CoeffInt k 3 : ℝ)) ≥
      z * (256 - 2048 * |δ| - 15360 * δ ^ 2 - 8192 * (1 / 5 : ℝ) * δ ^ 2) := by
    have hk_lb : ∀ k : Fin 8,
        256 - 2048 * |δ| - 15360 * δ ^ 2 - 8192 * (1 / 5 : ℝ) * δ ^ 2 ≤
        (b1CoeffInt k 0 : ℝ) + δ * (b1CoeffInt k 1 : ℝ) +
          δ ^ 2 * (b1CoeffInt k 2 : ℝ) + δ ^ 3 * (b1CoeffInt k 3 : ℝ) := by
      intro k
      obtain ⟨h0, h2, h1, h3⟩ := b1CoeffInt_vals k
      have hc0 : (b1CoeffInt k 0 : ℝ) = 256 := by exact_mod_cast h0
      have hc2 : (b1CoeffInt k 2 : ℝ) = -15360 := by exact_mod_cast h2
      have hc1 : -2048 * |δ| ≤ δ * (b1CoeffInt k 1 : ℝ) := by
        rcases h1 with h | h
        · have h' : (b1CoeffInt k 1 : ℝ) = 2048 := by exact_mod_cast h
          rw [h']; nlinarith [neg_abs_le δ, le_abs_self δ]
        · have h' : (b1CoeffInt k 1 : ℝ) = -2048 := by exact_mod_cast h
          rw [h']; nlinarith [neg_abs_le δ, le_abs_self δ]
      have hc3 : -(8192 * (1 / 5 : ℝ) * δ ^ 2) ≤ δ ^ 3 * (b1CoeffInt k 3 : ℝ) := by
        have hd3 : |δ ^ 3| ≤ (1 / 5 : ℝ) * δ ^ 2 := by
          have : δ ^ 3 = δ * δ ^ 2 := by ring
          rw [this, abs_mul, abs_sq]
          exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg δ)
        rcases h3 with h | h
        · have h' : (b1CoeffInt k 3 : ℝ) = -8192 := by exact_mod_cast h
          rw [h']; nlinarith [neg_abs_le (δ ^ 3), le_abs_self (δ ^ 3)]
        · have h' : (b1CoeffInt k 3 : ℝ) = 8192 := by exact_mod_cast h
          rw [h']; nlinarith [neg_abs_le (δ ^ 3), le_abs_self (δ ^ 3)]
      rw [hc0, hc2]
      linarith
    calc z * (256 - 2048 * |δ| - 15360 * δ ^ 2 - 8192 * (1 / 5 : ℝ) * δ ^ 2)
        = ∑ k : Fin 8, zFn k * (256 - 2048 * |δ| - 15360 * δ ^ 2 - 8192 * (1 / 5 : ℝ) * δ ^ 2) := by
          rw [← Finset.sum_mul]
          show z * _ = (∑ k : Fin 8, zFn k) * _
          rw [show ∑ k : Fin 8, zFn k = z from rfl]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk_lb k) (hzFn_nn k)
  have hb2_lb : -(960 * z ^ 2) ≤
      (1 / 2 : ℝ) * (∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * (b2SymInt k1 k2 : ℝ)) := by
    have hsum : -1920 * z ^ 2 ≤ ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * (b2SymInt k1 k2 : ℝ) := by
      have hterm : ∀ k1 k2 : Fin 8, zFn k1 * zFn k2 * (-1920 : ℝ) ≤ zFn k1 * zFn k2 * (b2SymInt k1 k2 : ℝ) :=
        fun k1 k2 => mul_le_mul_of_nonneg_left (by exact_mod_cast b2SymInt_ge k1 k2)
          (mul_nonneg (hzFn_nn k1) (hzFn_nn k2))
      have hz2 : ∑ k1 : Fin 8, ∑ k2 : Fin 8, zFn k1 * zFn k2 * (-1920 : ℝ) = -1920 * z ^ 2 := by
        have hmul_assoc : ∀ k1 k2 : Fin 8,
            zFn k1 * zFn k2 * (-1920 : ℝ) = (zFn k1 * (-1920 : ℝ)) * zFn k2 := fun _ _ => by ring
        simp_rw [hmul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [show ∑ k : Fin 8, zFn k = z from rfl]
        ring
      rw [← hz2]
      exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hterm k1 k2
    linarith
  have hrem_ub := rem2048_abs_le hA
  have hrem_div : -(132 * |δ| * z ^ 2 + 160 * δ ^ 2 * z ^ 2 + 120 * z ^ 3 +
      192 * |δ| * z ^ 3 + 96 * z ^ 4) ≤
      (2 * ∑ s : Fin 24, rem4Fn zFn δ s -
        ∑ r : Fin 4, ∑ c : Fin 4, ∑ p : Fin 6, rem3Fn zFn δ r c p) / 2048 := by
    have h1 := neg_le_of_abs_le hrem_ub
    linarith
  -- Combine into lower bound on bernA2 A
  have hmain : 10 * δ ^ 2 + z * (1 / 8 - |δ| - (15 / 2 + 4 / 5) * δ ^ 2) - 15 / 32 * z ^ 2 -
      (132 * |δ| * z ^ 2 + 160 * δ ^ 2 * z ^ 2 + 120 * z ^ 3 + 192 * |δ| * z ^ 3 + 96 * z ^ 4) ≤
      bernA2 A := by
    have hd4 : 0 ≤ 16384 * δ ^ 4 := by positivity
    linarith [h2048_eq, hb1_lb, hb2_lb, hrem_div]


  -- Simplify using 0 ≤ z ≤ 1/88
  set d2_c : ℝ := 10 - (15 / 2 + 4 / 5) * (1 / 88) - 160 * (1 / 88) ^ 2
  set cross_c : ℝ := 1 + 132 * (1 / 88) + 192 * (1 / 88) ^ 2
  set z_c : ℝ := 1 / 8 - (15 / 32 * (1 / 88) + 120 * (1 / 88) ^ 2 + 96 * (1 / 88) ^ 3)
  have hq_simp : d2_c * δ ^ 2 - cross_c * |δ| * z + z_c * z ≤ bernA2 A := by
    have hz1 : z ≤ 1 / 88 := hz_le
    have hz2 : z ^ 2 ≤ (1 / 88) ^ 2 := by nlinarith
    have h_d2 : (15 / 2 + 4 / 5) * z + 160 * z ^ 2 ≤ (15 / 2 + 4 / 5) * (1 / 88) + 160 * (1 / 88) ^ 2 := by
      nlinarith
    have h_cr : 1 + 132 * z + 192 * z ^ 2 ≤ cross_c := by
      dsimp only [cross_c]; nlinarith
    have h_zc : 15 / 32 * z + 120 * z ^ 2 + 96 * z ^ 3 ≤
        15 / 32 * (1 / 88) + 120 * (1 / 88) ^ 2 + 96 * (1 / 88) ^ 3 := by
      nlinarith [sq_nonneg z]
    have hd2_term : d2_c * δ ^ 2 ≤ 10 * δ ^ 2 - ((15 / 2 + 4 / 5) * z + 160 * z ^ 2) * δ ^ 2 := by
      dsimp only [d2_c]
      nlinarith [sq_nonneg δ]
    have hcr_term : -(cross_c * |δ| * z) ≤ -((1 + 132 * z + 192 * z ^ 2) * |δ| * z) := by
      have hm := mul_le_mul_of_nonneg_right h_cr (mul_nonneg (abs_nonneg δ) hz_nn)
      linarith [show (1 + 132 * z + 192 * z ^ 2) * (|δ| * z) = (1 + 132 * z + 192 * z ^ 2) * |δ| * z by ring]
    have hzc_term : z_c * z ≤ z / 8 - (15 / 32 * z + 120 * z ^ 2 + 96 * z ^ 3) * z := by
      have hm := mul_le_mul_of_nonneg_right h_zc hz_nn
      dsimp only [z_c]
      linarith
    have hsum := add_le_add (add_le_add hd2_term hcr_term) hzc_term
    have hL : d2_c * δ ^ 2 + -(cross_c * |δ| * z) + z_c * z =
        d2_c * δ ^ 2 - cross_c * |δ| * z + z_c * z := by ring
    have hR : 10 * δ ^ 2 - ((15 / 2 + 4 / 5) * z + 160 * z ^ 2) * δ ^ 2 +
        -((1 + 132 * z + 192 * z ^ 2) * |δ| * z) +
        (z / 8 - (15 / 32 * z + 120 * z ^ 2 + 96 * z ^ 3) * z) =
        10 * δ ^ 2 + z * (1 / 8 - |δ| - (15 / 2 + 4 / 5) * δ ^ 2) - 15 / 32 * z ^ 2 -
        (132 * |δ| * z ^ 2 + 160 * δ ^ 2 * z ^ 2 + 120 * z ^ 3 + 192 * |δ| * z ^ 3 + 96 * z ^ 4) := by
      ring
    rw [hL, hR] at hsum
    exact hsum.trans hmain
  have hd2_pos : 0 < d2_c := by dsimp only [d2_c]; norm_num
  have hmargin : 0 < z_c - cross_c ^ 2 / (4 * d2_c) * (1 / 88) := by
    dsimp only [z_c, cross_c, d2_c]; norm_num
  set eps_z : ℝ := z_c - cross_c ^ 2 / (4 * d2_c) * (1 / 88)
  have hsos : d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 + eps_z * z ≤
      d2_c * δ ^ 2 - cross_c * |δ| * z + z_c * z := by
    have hid : d2_c * δ ^ 2 - cross_c * |δ| * z + z_c * z -
        (d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 + eps_z * z) =
        cross_c ^ 2 / (4 * d2_c) * (1 / 88 - z) * z := by
      dsimp only [eps_z]
      have hd2_ne : d2_c ≠ 0 := hd2_pos.ne'
      rw [← sq_abs δ]
      field_simp [hd2_ne]
      ring
    have hnn : 0 ≤ cross_c ^ 2 / (4 * d2_c) * (1 / 88 - z) * z := by
      have : 0 ≤ 1 / 88 - z := by linarith
      positivity
    linarith
  have hle_bern : d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 + eps_z * z ≤ bernA2 A :=
    hsos.trans hq_simp
  have hsq_nn : 0 ≤ d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 := by positivity
  have hz_term_nn : 0 ≤ eps_z * z := mul_nonneg hmargin.le hz_nn
  refine ⟨by linarith [hle_bern, hsq_nn, hz_term_nn], ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have hsum_zero : d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 + eps_z * z = 0 :=
      le_antisymm (h0 ▸ hle_bern) (add_nonneg hsq_nn hz_term_nn)
    have hsq_le : d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 ≤ 0 := by
      have h := add_le_add_right hz_term_nn (d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2)
      rwa [add_zero, hsum_zero] at h
    have hsq_zero : d2_c * (|δ| - cross_c / (2 * d2_c) * z) ^ 2 = 0 :=
      le_antisymm hsq_le hsq_nn
    have hz_term_le : eps_z * z ≤ 0 := by
      have h := add_le_add_left hsq_nn (eps_z * z)
      rwa [zero_add, hsum_zero] at h
    have hz_term_zero : eps_z * z = 0 :=
      le_antisymm hz_term_le hz_term_nn
    have hz_zero : z = 0 := (mul_eq_zero.mp hz_term_zero).resolve_left hmargin.ne'
    have h_abs_zero : (|δ| - cross_c / (2 * d2_c) * z) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq_zero).resolve_left hd2_pos.ne'
    have h_abs : |δ| - cross_c / (2 * d2_c) * z = 0 := sq_eq_zero_iff.mp h_abs_zero
    have hd_zero : δ = 0 := by
      have h_abs0 : |δ| = 0 := by simpa [hz_zero] using h_abs
      exact abs_eq_zero.mp h_abs0
    have hzFn_zero : ∀ k : Fin 8, zFn k = 0 := fun k =>
      le_antisymm (hz_zero ▸ Finset.single_le_sum (fun j _ => hzFn_nn j) (Finset.mem_univ k)) (hzFn_nn k)
    rw [fourCycle_decompose hA]
    simp only [show fcDelta A = 0 from hd_zero, zero_smul, add_zero]
    have hsum0 : ∑ k : Fin 8, fcZVec A k • fcEMat k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [show fcZVec A k = 0 from hzFn_zero k, zero_smul]
    rw [hsum0, add_zero]
  · rw [h0]
    exact bernA2_stdFourCycleMidpoint.1

/-! ### 4. Lemma L7: Reduction of the `ε = 1 / 4000` 4-Cycle Ball to L6 -/

private lemma isDoublyStochastic_submatrix_perm {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (σ τ : Equiv.Perm (Fin 4)) :
    IsDoublyStochastic (A.submatrix σ τ) :=
  ⟨fun i j => hA.nonneg (σ i) (τ j),
   fun i => by
     simp only [Matrix.submatrix_apply]
     rw [Equiv.sum_comp τ (fun j => A (σ i) j)]
     exact hA.row_sum (σ i),
   fun j => by
     simp only [Matrix.submatrix_apply]
     rw [Equiv.sum_comp σ (fun i => A i (τ j))]
     exact hA.col_sum (τ j)⟩

private lemma walshY_submatrix_liftPerm3 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ τ : Equiv.Perm (Fin 3)) :
    walshY (A.submatrix (liftPerm3 σ) (liftPerm3 τ)) = (walshY A).submatrix σ τ := by
  have hsub : A.submatrix (liftPerm3 σ) (liftPerm3 τ) =
      ((A.submatrix (liftPerm3 σ) id).transpose.submatrix (liftPerm3 τ) id).transpose := by
    ext i j; rfl
  unfold walshY
  rw [hsub, walshBlock_transpose, walshBlock_submatrix_liftPerm3,
    walshBlock_transpose, walshBlock_submatrix_liftPerm3]
  ext i j; rfl

private lemma walshZ_submatrix_id_liftPerm3 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (τ : Equiv.Perm (Fin 3)) :
    walshZ (A.submatrix id (liftPerm3 τ)) = walshZ A := by
  have h1 : ⇑(liftPerm3 (Equiv.refl (Fin 3))) = (id : Fin 4 → Fin 4) := by
    ext i; fin_cases i <;> rfl
  have hY : walshY (A.submatrix id (liftPerm3 τ)) = (walshY A).submatrix id τ := by
    have h := walshY_submatrix_liftPerm3 A (Equiv.refl (Fin 3)) τ
    rw [h1] at h
    exact h
  ext i j
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, hY, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp τ (fun k => walshY A i k * walshY A j k)

private lemma walshZ_submatrix_liftPerm3_id (A : Matrix (Fin 4) (Fin 4) ℝ)
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    walshZ (A.submatrix (liftPerm3 σ) id) i j = walshZ A (σ i) (σ j) := by
  have h1 : ⇑(liftPerm3 (Equiv.refl (Fin 3))) = (id : Fin 4 → Fin 4) := by
    ext x; fin_cases x <;> rfl
  have hY : walshY (A.submatrix (liftPerm3 σ) id) = (walshY A).submatrix σ id := by
    have h := walshY_submatrix_liftPerm3 A σ (Equiv.refl (Fin 3))
    rw [h1] at h
    exact h
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, hY, Matrix.submatrix_apply, id_eq]

private lemma walshK_submatrix_id_liftPerm3 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (τ : Equiv.Perm (Fin 3)) :
    walshK (A.submatrix id (liftPerm3 τ)) = walshK A := by
  simp only [walshK, walshZ_submatrix_id_liftPerm3]

private lemma walshK_submatrix_swap12_id (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshK (A.submatrix (liftPerm3 (Equiv.swap (1 : Fin 3) 2)) id) = walshK A := by
  simp only [walshK, walshZ_submatrix_liftPerm3_id]
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  rw [hs0, hs1, hs2, walshZ_symm A 1 2]
  ring

private def fcV1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def fcV3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

private lemma walshY_submatrix_fcV1_id (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshY (A.submatrix fcV1 id) i j = (if i = 0 then 1 else -1) * walshY A i j := by
  have h0 : fcV1 0 = 1 := by decide
  have h1 : fcV1 1 = 0 := by decide
  have h2 : fcV1 2 = 3 := by decide
  have h3 : fcV1 3 = 2 := by decide
  fin_cases i <;> fin_cases j <;>
    (simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
       id_eq, Fin.sum_univ_four, H4, h0, h1, h2, h3]; norm_num [Fin.ext_iff]; ring)

private lemma walshY_submatrix_id_fcV1 (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshY (A.submatrix id fcV1) i j = walshY A i j * (if j = 0 then 1 else -1) := by
  have hsub : A.submatrix id fcV1 = (A.transpose.submatrix fcV1 id).transpose := by
    ext r c; rfl
  have hY : walshY (A.submatrix id fcV1) = (walshY (A.transpose.submatrix fcV1 id)).transpose := by
    unfold walshY
    rw [hsub, walshBlock_transpose]
  rw [hY, Matrix.transpose_apply, walshY_submatrix_fcV1_id]
  unfold walshY
  rw [walshBlock_transpose, Matrix.transpose_apply]
  ring

private lemma walshY_submatrix_fcV3_id (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshY (A.submatrix fcV3 id) i j = (if i = 2 then 1 else -1) * walshY A i j := by
  have h0 : fcV3 0 = 3 := by decide
  have h1 : fcV3 1 = 2 := by decide
  have h2 : fcV3 2 = 1 := by decide
  have h3 : fcV3 3 = 0 := by decide
  fin_cases i <;> fin_cases j <;>
    (simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
       id_eq, Fin.sum_univ_four, H4, h0, h1, h2, h3]; norm_num [Fin.ext_iff]; ring)

private lemma walshZ_submatrix_fcV1_id (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshZ (A.submatrix fcV1 id) i j =
      (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) * walshZ A i j := by
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, walshY_submatrix_fcV1_id,
    Fin.sum_univ_three]
  ring

private lemma walshZ_submatrix_fcV3_id (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshZ (A.submatrix fcV3 id) i j =
      (if i = 2 then 1 else -1) * (if j = 2 then 1 else -1) * walshZ A i j := by
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, walshY_submatrix_fcV3_id,
    Fin.sum_univ_three]
  ring

private lemma walshZ_submatrix_id_fcV1 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshZ (A.submatrix id fcV1) = walshZ A := by
  ext i j
  simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, walshY_submatrix_id_fcV1,
    Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

private lemma walshK_submatrix_fcV1_id (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshK (A.submatrix fcV1 id) = walshK A := by
  simp only [walshK, walshZ_submatrix_fcV1_id]
  norm_num [Fin.ext_iff]

private lemma walshK_submatrix_fcV3_id (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshK (A.submatrix fcV3 id) = walshK A := by
  simp only [walshK, walshZ_submatrix_fcV3_id]
  norm_num [Fin.ext_iff]

private lemma walshY_col_sq_le_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (j : Fin 3) :
    ∑ i : Fin 3, walshY A i j ^ 2 ≤ 1 := by
  let s : Fin 4 → ℝ := fun c => 2 * H4 c j.succ
  have hs : ∀ c : Fin 4, |s c| = 1 := fun c => by
    dsimp only [s]
    fin_cases j <;> fin_cases c <;> (simp only [H4, Matrix.of_apply]; norm_num [Fin.ext_iff])
  let v : Fin 4 → ℝ := fun r => ∑ c : Fin 4, A r c * s c
  have hv_abs : ∀ r : Fin 4, |v r| ≤ 1 := fun r => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    calc ∑ c : Fin 4, |A r c * s c|
        = ∑ c : Fin 4, A r c := Finset.sum_congr rfl fun c _ => by
          rw [abs_mul, abs_of_nonneg (hA.nonneg r c), hs c, mul_one]
      _ = 1 := hA.row_sum r
  have hv_sq : ∀ r : Fin 4, v r ^ 2 ≤ 1 := fun r => by
    have h := abs_le.mp (hv_abs r)
    nlinarith only [h.1, h.2]
  have hy0 : walshY A 0 j = (v 0 + v 1 - v 2 - v 3) / 4 := by
    dsimp only [v, s]
    fin_cases j <;> (simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, H4]; norm_num [Fin.ext_iff]; ring)
  have hy1 : walshY A 1 j = (v 0 - v 1 + v 2 - v 3) / 4 := by
    dsimp only [v, s]
    fin_cases j <;> (simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, H4]; norm_num [Fin.ext_iff]; ring)
  have hy2 : walshY A 2 j = (v 0 - v 1 - v 2 + v 3) / 4 := by
    dsimp only [v, s]
    fin_cases j <;> (simp only [walshY, walshBlock, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, H4]; norm_num [Fin.ext_iff]; ring)
  have hid : ∑ i : Fin 3, walshY A i j ^ 2 + ((v 0 + v 1 + v 2 + v 3) / 4) ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 4 := by
    rw [Fin.sum_univ_three, hy0, hy1, hy2]
    ring
  have hnn : 0 ≤ ((v 0 + v 1 + v 2 + v 3) / 4) ^ 2 := sq_nonneg _
  linarith only [hid, hnn, hv_sq 0, hv_sq 1, hv_sq 2, hv_sq 3]

private lemma fourCycle_ball_col_min_le {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A)
    (hs_lo : 1 - 1 / 2000 ≤ walshS A) (hs_hi : walshS A ≤ 1 + 3 / 4000)
    (hz0_lo : 1 / 3 ≤ walshZ A 0 0) (hz0_hi : walshZ A 0 0 ≤ 1)
    (hz1_lo : 1 / 3 ≤ walshZ A 1 1) (hz1_hi : walshZ A 1 1 ≤ 1)
    (hz2_hi : walshZ A 2 2 ≤ 1 / 4000)
    (hbern : bernA2 A ≤ 0)
    (hC20 : ((walshY A).transpose * walshY A) 2 2 ≤ ((walshY A).transpose * walshY A) 0 0)
    (hC21 : ((walshY A).transpose * walshY A) 2 2 ≤ ((walshY A).transpose * walshY A) 1 1) :
    ((walshY A).transpose * walshY A) 2 2 ≤ 9 / 2000 := by
  set W := (walshY A).transpose * walshY A
  have hW_eq : ∀ j : Fin 3, W j j = ∑ i : Fin 3, walshY A i j ^ 2 := fun j => by
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hW_nn : ∀ j : Fin 3, 0 ≤ W j j := fun j => by
    rw [hW_eq j]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hW_le1 : ∀ j : Fin 3, W j j ≤ 1 := fun j => by
    rw [hW_eq j]; exact walshY_col_sq_le_one hA j
  have hW_sum : W 0 0 + W 1 1 + W 2 2 = walshS A := by
    rw [hW_eq 0, hW_eq 1, hW_eq 2, walshS_eq_trace_Z]
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hC2_ub0 : W 2 2 ≤ 7 / 20 := by linarith only [hW_sum, hs_hi, hC20, hC21]
  have hge := bernA2_ge_H3_with_Qcol hA
  have hp0 : -(1 / 32) ≤ psiH3 (walshZ A 0 0) := psiH3_ge_neg_inv32 hz0_lo hz0_hi
  have hp1 : -(1 / 32) ≤ psiH3 (walshZ A 1 1) := psiH3_ge_neg_inv32 hz1_lo hz1_hi
  have hz2_nn : 0 ≤ walshZ A 2 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hp2 : -((1 / 4000 : ℝ) ^ 2 / 4) ≤ psiH3 (walshZ A 2 2) := by
    rw [psiH3_eq_small (by linarith only [hz2_hi])]
    nlinarith only [hz2_nn, hz2_hi]
  have hs_poly : (2 * (1 - 1 / 2000 : ℝ) ^ 2 + 5 * (1 - 1 / 2000) - 6) / 16 ≤
      (2 * walshS A ^ 2 + 5 * walshS A - 6) / 16 := by
    nlinarith only [hs_lo]
  have hQcol_ub : Qcol (walshY A) ≤ (W 0 0 + W 1 1) / 8 + qStar (W 2 2) := by
    have h1 := Qcol_le_sum_qStar hA
    rw [Fin.sum_univ_three] at h1
    have hq0 : qStar (W 0 0) ≤ W 0 0 / 8 := qStar_le_eighth (hW_nn 0) (hW_le1 0)
    have hq1 : qStar (W 1 1) ≤ W 1 1 / 8 := qStar_le_eighth (hW_nn 1) (hW_le1 1)
    change Qcol (walshY A) ≤ qStar (W 0 0) + qStar (W 1 1) + qStar (W 2 2) at h1
    linarith only [h1, hq0, hq1]
  have hK_nn : 0 ≤ walshK A := walshK_nonneg A
  have hrhs : 3 / 2 * (W 2 2 / 8 - qStar (W 2 2)) ≤ 17999 / 64000000 := by
    have hsplit : walshS A / 8 - Qcol (walshY A) ≥ W 2 2 / 8 - qStar (W 2 2) := by
      linarith only [hW_sum, hQcol_ub]
    linarith only [hge, hbern, hp0, hp1, hp2, hs_poly, hK_nn, hsplit]
  have hC2_lt : W 2 2 < 1 / 4 := by
    by_contra hge_q
    push Not at hge_q
    by_cases hle3 : W 2 2 ≤ 1 / 3
    · have hq : qStar (W 2 2) = W 2 2 ^ 2 / 3 := by
        simp only [qStar, hle3, ↓reduceIte]
      have hid : W 2 2 / 8 - W 2 2 ^ 2 / 3 =
          1 / 216 + (1 / 3 - W 2 2) * (W 2 2 - 1 / 24) / 3 := by ring
      have hpos : 0 ≤ (1 / 3 - W 2 2) * (W 2 2 - 1 / 24) / 3 := by
        have ha : 0 ≤ 1 / 3 - W 2 2 := by linarith only [hle3]
        have hb : 0 ≤ W 2 2 - 1 / 24 := by linarith only [hge_q]
        positivity
      rw [hq] at hrhs
      linarith only [hrhs, hid, hpos]
    · push Not at hle3
      have hle2 : W 2 2 ≤ 1 / 2 := by linarith only [hC2_ub0]
      have hnot3 : ¬ W 2 2 ≤ 1 / 3 := by linarith only [hle3]
      have hq : qStar (W 2 2) = (16 + 8 * √(6 * W 2 2 - 2) ^ 3 + 3 * √(6 * W 2 2 - 2) ^ 4) / 432 := by
        simp only [qStar, hnot3, hle2, ↓reduceIte]
      set t := √(6 * W 2 2 - 2)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht_le : t ≤ 1 / 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hC2_ub0]⟩
      have ht3 : t ^ 3 ≤ 1 / 27 := by
        have h2 : t ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith only [ht_nn, ht_le]
        nlinarith only [ht_nn, ht_le, h2]
      have ht4 : t ^ 4 ≤ 1 / 81 := by
        have h2 : t ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith only [ht_nn, ht_le]
        nlinarith only [h2]
      have hq_ub : qStar (W 2 2) ≤ 49 / 1296 := by
        rw [hq]; linarith only [ht3, ht4]
      linarith only [hrhs, hq_ub, hle3]
  have hle3 : W 2 2 ≤ 1 / 3 := by linarith only [hC2_lt]
  have hq : qStar (W 2 2) = W 2 2 ^ 2 / 3 := by
    simp only [qStar, hle3, ↓reduceIte]
  rw [hq] at hrhs
  have hquad : W 2 2 ^ 2 / 3 ≤ W 2 2 / 12 := by
    nlinarith only [hW_nn 2, hC2_lt]
  linarith only [hrhs, hquad]

private lemma prod_three_sq_sum_le (a b c : ℝ) :
    a * b + a * c + b * c ≤ (a + b + c) ^ 2 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma cs3_sq (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

private lemma fourCycle_ball_entry_lb {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A)
    (ha_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 0 0) (ha_hi : walshZ A 0 0 ≤ 1 / 2 + 1 / 4000)
    (hc_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 2 2) (hc_hi : walshZ A 2 2 ≤ 1 / 2 + 1 / 4000)
    (hb_hi : walshZ A 1 1 ≤ 1 / 4000)
    (hC2_hi : ((walshY A).transpose * walshY A) 1 1 ≤ 9 / 2000)
    (hK_hi : walshK A ≤ 1 / 4000)
    (hbern : bernA2 A ≤ 0) :
    43 / 100 ≤ |walshY A 0 0| ∧ 43 / 100 ≤ |walshY A 0 2| ∧
    43 / 100 ≤ |walshY A 2 0| ∧ 43 / 100 ≤ |walshY A 2 2| ∧
    |walshY A 0 0 * walshY A 2 0 + walshY A 0 2 * walshY A 2 2| ≤ 1 / 89 + 9 / 4000 := by
  set Y := walshY A
  set u0 := Y 0 0; set u1 := Y 0 2; set v0 := Y 2 0; set v1 := Y 2 2
  set R1_sq := u0 ^ 2 + u1 ^ 2
  set R2_sq := v0 ^ 2 + v1 ^ 2
  have hz0 : walshZ A 0 0 = u0 ^ 2 + Y 0 1 ^ 2 + u1 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, u0, u1]; ring
  have hz1 : walshZ A 1 1 = Y 1 0 ^ 2 + Y 1 1 ^ 2 + Y 1 2 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y]; ring
  have hz2 : walshZ A 2 2 = v0 ^ 2 + Y 2 1 ^ 2 + v1 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, v0, v1]; ring
  have hz1_nn : 0 ≤ walshZ A 1 1 := by rw [hz1]; positivity
  have hw1_eq : ((walshY A).transpose * walshY A) 1 1 = Y 0 1 ^ 2 + Y 1 1 ^ 2 + Y 2 1 ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y]; ring
  have hcol_mid : Y 0 1 ^ 2 + Y 2 1 ^ 2 ≤ 9 / 2000 := by
    have h := hC2_hi; rw [hw1_eq] at h; linarith only [h, sq_nonneg (Y 1 1)]
  have hR1_le : R1_sq ≤ 1 / 2 + 1 / 4000 := by
    linarith only [hz0, ha_hi, sq_nonneg (Y 0 1)]
  have hR2_le : R2_sq ≤ 1 / 2 + 1 / 4000 := by
    linarith only [hz2, hc_hi, sq_nonneg (Y 2 1)]
  have hRsum_lo : 1 - 1 / 2000 - 9 / 2000 ≤ R1_sq + R2_sq := by
    linarith only [hz0, hz2, ha_lo, hc_lo, hcol_mid]
  have hRsum_hi : R1_sq + R2_sq ≤ 1 + 1 / 2000 := by linarith only [hR1_le, hR2_le]
  have hRdiff_ub : |R1_sq - R2_sq| ≤ 1 / 200 := by
    rw [abs_le]
    have h01 : 0 ≤ Y 0 1 ^ 2 := sq_nonneg _
    have h21 : 0 ≤ Y 2 1 ^ 2 := sq_nonneg _
    constructor <;> linarith only [hz0, hz2, ha_lo, ha_hi, hc_lo, hc_hi, hcol_mid, h01, h21]
  have hdot_ub : |u0 * v0 + u1 * v1| ≤ 1 / 89 + 9 / 4000 := by
    have hZ02 : walshZ A 0 2 = u0 * v0 + Y 0 1 * Y 2 1 + u1 * v1 := by
      simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, u0, u1, v0, v1]
    have hz02_sq : walshZ A 0 2 ^ 2 ≤ (1 / 89 : ℝ) ^ 2 := by
      have hk_def : walshK A = 2 * (walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2) := rfl
      have h01 : 0 ≤ walshZ A 0 1 ^ 2 := sq_nonneg _
      have h12 : 0 ≤ walshZ A 1 2 ^ 2 := sq_nonneg _
      linarith only [hK_hi, hk_def, h01, h12]
    have hZ02_abs : |walshZ A 0 2| ≤ 1 / 89 := by
      rw [abs_le]
      constructor <;> nlinarith only [hz02_sq]
    have hcross : |Y 0 1 * Y 2 1| ≤ 9 / 4000 := by
      rw [abs_le]
      constructor <;> nlinarith only [hcol_mid, sq_nonneg (Y 0 1 + Y 2 1), sq_nonneg (Y 0 1 - Y 2 1)]
    have hid : u0 * v0 + u1 * v1 = walshZ A 0 2 - Y 0 1 * Y 2 1 := by linarith only [hZ02]
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add hZ02_abs hcross)
  set Q_core := u0 ^ 2 * u1 ^ 2 + v0 ^ 2 * v1 ^ 2 + u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2
  have hQ_tiny : Qmat Y - Q_core ≤
      (9 / 2000) * (1 / 2 + 1 / 4000) + (1 / 4000) ^ 2 / 3 +
        (1 / 4000) * (1 + 1 / 2000) + (9 / 2000) ^ 2 / 3 := by
    have hQ_id : Qmat Y - Q_core =
        (Y 0 1 ^ 2 * R1_sq + Y 2 1 ^ 2 * R2_sq) +
        (Y 1 0 ^ 2 * Y 1 1 ^ 2 + Y 1 0 ^ 2 * Y 1 2 ^ 2 + Y 1 1 ^ 2 * Y 1 2 ^ 2) +
        (Y 1 0 ^ 2 * (u0 ^ 2 + v0 ^ 2) + Y 1 2 ^ 2 * (u1 ^ 2 + v1 ^ 2)) +
        (Y 0 1 ^ 2 * Y 1 1 ^ 2 + Y 0 1 ^ 2 * Y 2 1 ^ 2 + Y 1 1 ^ 2 * Y 2 1 ^ 2) := by
      simp only [Qmat, Qrow, Qcol, Fin.sum_univ_three, Y, Q_core, R1_sq, R2_sq, u0, u1, v0, v1]
      ring
    have ht1 : Y 0 1 ^ 2 * R1_sq + Y 2 1 ^ 2 * R2_sq ≤ (9 / 2000) * (1 / 2 + 1 / 4000) := by
      have h1 : Y 0 1 ^ 2 * R1_sq ≤ Y 0 1 ^ 2 * (1 / 2 + 1 / 4000) :=
        mul_le_mul_of_nonneg_left hR1_le (sq_nonneg _)
      have h2 : Y 2 1 ^ 2 * R2_sq ≤ Y 2 1 ^ 2 * (1 / 2 + 1 / 4000) :=
        mul_le_mul_of_nonneg_left hR2_le (sq_nonneg _)
      linarith only [h1, h2, hcol_mid]
    have ht2 : Y 1 0 ^ 2 * Y 1 1 ^ 2 + Y 1 0 ^ 2 * Y 1 2 ^ 2 + Y 1 1 ^ 2 * Y 1 2 ^ 2 ≤
        (1 / 4000) ^ 2 / 3 := by
      have h1 := prod_three_sq_sum_le (Y 1 0 ^ 2) (Y 1 1 ^ 2) (Y 1 2 ^ 2)
      rw [← hz1] at h1
      nlinarith only [h1, hz1_nn, hb_hi]
    have ht3 : Y 1 0 ^ 2 * (u0 ^ 2 + v0 ^ 2) + Y 1 2 ^ 2 * (u1 ^ 2 + v1 ^ 2) ≤
        (1 / 4000) * (1 + 1 / 2000) := by
      have huv0 : u0 ^ 2 + v0 ^ 2 ≤ 1 + 1 / 2000 := by linarith only [hRsum_hi, sq_nonneg u1, sq_nonneg v1]
      have huv1 : u1 ^ 2 + v1 ^ 2 ≤ 1 + 1 / 2000 := by linarith only [hRsum_hi, sq_nonneg u0, sq_nonneg v0]
      have h1 : Y 1 0 ^ 2 * (u0 ^ 2 + v0 ^ 2) ≤ Y 1 0 ^ 2 * (1 + 1 / 2000) :=
        mul_le_mul_of_nonneg_left huv0 (sq_nonneg _)
      have h2 : Y 1 2 ^ 2 * (u1 ^ 2 + v1 ^ 2) ≤ Y 1 2 ^ 2 * (1 + 1 / 2000) :=
        mul_le_mul_of_nonneg_left huv1 (sq_nonneg _)
      have h1012 : Y 1 0 ^ 2 + Y 1 2 ^ 2 ≤ 1 / 4000 := by linarith only [hz1, hb_hi, sq_nonneg (Y 1 1)]
      nlinarith only [h1, h2, h1012]
    have ht4 : Y 0 1 ^ 2 * Y 1 1 ^ 2 + Y 0 1 ^ 2 * Y 2 1 ^ 2 + Y 1 1 ^ 2 * Y 2 1 ^ 2 ≤
        (9 / 2000) ^ 2 / 3 := by
      have h1 := prod_three_sq_sum_le (Y 0 1 ^ 2) (Y 1 1 ^ 2) (Y 2 1 ^ 2)
      rw [← hw1_eq] at h1
      have hw1_nn : 0 ≤ ((walshY A).transpose * walshY A) 1 1 := by rw [hw1_eq]; positivity
      nlinarith only [h1, hw1_nn, hC2_hi]
    linarith only [hQ_id, ht1, ht2, ht3, ht4]
  have hper1 : |Y.permanent| ≤ 9 / 1000 := by
    have hpe : Y.permanent = Y 1 0 * (Y 0 1 * v1 + u1 * Y 2 1) +
        Y 1 1 * (u0 * v1 + u1 * v0) + Y 1 2 * (u0 * Y 2 1 + Y 0 1 * v0) := by
      simp only [permanent_fin3, Y, u0, u1, v0, v1]; ring
    have hcs := cs3_sq (Y 1 0) (Y 1 1) (Y 1 2)
      (Y 0 1 * v1 + u1 * Y 2 1) (u0 * v1 + u1 * v0) (u0 * Y 2 1 + Y 0 1 * v0)
    rw [← hpe, ← hz1] at hcs
    have ha : (Y 0 1 * v1 + u1 * Y 2 1) ^ 2 ≤ 2 * (Y 0 1 ^ 2 * v1 ^ 2 + u1 ^ 2 * Y 2 1 ^ 2) := by
      nlinarith only [sq_nonneg (Y 0 1 * v1 - u1 * Y 2 1)]
    have hc : (u0 * Y 2 1 + Y 0 1 * v0) ^ 2 ≤ 2 * (u0 ^ 2 * Y 2 1 ^ 2 + Y 0 1 ^ 2 * v0 ^ 2) := by
      nlinarith only [sq_nonneg (u0 * Y 2 1 - Y 0 1 * v0)]
    have hac : (Y 0 1 * v1 + u1 * Y 2 1) ^ 2 + (u0 * Y 2 1 + Y 0 1 * v0) ^ 2 ≤
        2 * (9 / 2000) * (1 / 2 + 1 / 4000) := by
      have h01 : 2 * (Y 0 1 ^ 2 * R2_sq) ≤ 2 * (Y 0 1 ^ 2 * (1 / 2 + 1 / 4000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2_le (sq_nonneg _)) (by norm_num)
      have h21 : 2 * (Y 2 1 ^ 2 * R1_sq) ≤ 2 * (Y 2 1 ^ 2 * (1 / 2 + 1 / 4000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1_le (sq_nonneg _)) (by norm_num)
      have hring : 2 * (Y 0 1 ^ 2 * v1 ^ 2 + u1 ^ 2 * Y 2 1 ^ 2) +
          2 * (u0 ^ 2 * Y 2 1 ^ 2 + Y 0 1 ^ 2 * v0 ^ 2) =
          2 * (Y 0 1 ^ 2 * R2_sq) + 2 * (Y 2 1 ^ 2 * R1_sq) := by
        dsimp only [R1_sq, R2_sq]; ring
      linarith only [ha, hc, h01, h21, hring, hcol_mid]
    have hmid : (u0 * v1 + u1 * v0) ^ 2 ≤ (1 / 2 + 1 / 4000) ^ 2 := by
      have h1 : (u0 * v1 + u1 * v0) ^ 2 ≤ R1_sq * R2_sq := by
        dsimp only [R1_sq, R2_sq]; nlinarith only [sq_nonneg (u0 * v0 - u1 * v1)]
      have h2 : R1_sq * R2_sq ≤ (1 / 2 + 1 / 4000) ^ 2 := by
        have hR1_nn : 0 ≤ R1_sq := by dsimp only [R1_sq]; positivity
        have hR2_nn : 0 ≤ R2_sq := by dsimp only [R2_sq]; positivity
        nlinarith only [hR1_le, hR2_le, hR1_nn, hR2_nn]
      linarith only [h1, h2]
    have hsum_rhs : (Y 0 1 * v1 + u1 * Y 2 1) ^ 2 + (u0 * v1 + u1 * v0) ^ 2 +
        (u0 * Y 2 1 + Y 0 1 * v0) ^ 2 ≤ 2 * (9 / 2000) * (1 / 2 + 1 / 4000) + (1 / 2 + 1 / 4000) ^ 2 := by
      linarith only [hac, hmid]
    have hper_sq : Y.permanent ^ 2 ≤ (9 / 1000 : ℝ) ^ 2 := by
      have hprod : walshZ A 1 1 * ((Y 0 1 * v1 + u1 * Y 2 1) ^ 2 + (u0 * v1 + u1 * v0) ^ 2 +
          (u0 * Y 2 1 + Y 0 1 * v0) ^ 2) ≤
          (1 / 4000) * (2 * (9 / 2000) * (1 / 2 + 1 / 4000) + (1 / 2 + 1 / 4000) ^ 2) :=
        mul_le_mul hb_hi hsum_rhs (by positivity) (by norm_num)
      linarith only [hcs, hprod]
    rw [abs_le]
    constructor <;> nlinarith only [hper_sq]
  have hs_lo : 1 - 1 / 2000 ≤ walshS A := by
    rw [walshS_eq_trace_Z]; linarith only [ha_lo, hc_lo, hz1_nn]
  have hu_lo : 2 * (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshU A := by
    have hu_ge : walshZ A 0 0 ^ 2 + walshZ A 2 2 ^ 2 ≤ walshU A := by
      simp only [walshU, frobNormSq, Fin.sum_univ_three]
      linarith only [sq_nonneg (walshZ A 0 1), sq_nonneg (walshZ A 0 2),
        sq_nonneg (walshZ A 1 0), sq_nonneg (walshZ A 1 1),
        sq_nonneg (walshZ A 1 2), sq_nonneg (walshZ A 2 0),
        sq_nonneg (walshZ A 2 1)]
    have ha_sq : (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshZ A 0 0 ^ 2 := by nlinarith only [ha_lo]
    have hc_sq : (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshZ A 2 2 ^ 2 := by nlinarith only [hc_lo]
    linarith only [hu_ge, ha_sq, hc_sq]
  have hQcore_lo :
      2 / 3 * ((1 - 1 / 2000 : ℝ) / 8 + (1 - 1 / 2000) ^ 2 / 8 +
        2 * (1 / 2 - 1 / 4000) ^ 2 / 4 - 3 / 4 * (9 / 1000)) -
      ((9 / 2000) * (1 / 2 + 1 / 4000) + (1 / 4000) ^ 2 / 3 +
        (1 / 4000) * (1 + 1 / 2000) + (9 / 2000) ^ 2 / 3) ≤ Q_core := by
    have hbe := bernA2_eq hA
    have hs_sq : (1 - 1 / 2000 : ℝ) ^ 2 ≤ walshS A ^ 2 := by nlinarith only [hs_lo]
    have hper_lo : -(9 / 1000 : ℝ) ≤ Y.permanent := (abs_le.mp hper1).1
    linarith only [hbe, hbern, hs_lo, hs_sq, hu_lo, hper_lo, hQ_tiny]
  set d1 := u0 ^ 2 - u1 ^ 2
  set d2 := v0 ^ 2 - v1 ^ 2
  have hB_id : (d1 - d2) ^ 2 = (R1_sq + R2_sq) ^ 2 - 4 * Q_core := by
    dsimp only [d1, d2, R1_sq, R2_sq, Q_core]; ring
  have hA_id : (d1 + d2) ^ 2 + 4 * (u0 * u1 + v0 * v1) ^ 2 =
      (R1_sq - R2_sq) ^ 2 + 4 * (u0 * v0 + u1 * v1) ^ 2 := by
    dsimp only [d1, d2, R1_sq, R2_sq]; ring
  have hB_sq : (d1 - d2) ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
    have hsum_sq : (R1_sq + R2_sq) ^ 2 ≤ (1 + 1 / 2000 : ℝ) ^ 2 := by
      have hnn : 0 ≤ R1_sq + R2_sq := by linarith only [hRsum_lo]
      nlinarith only [hRsum_hi, hnn]
    linarith only [hB_id, hQcore_lo, hsum_sq]
  have hA_sq : (d1 + d2) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
    have hcross_nn : 0 ≤ 4 * (u0 * u1 + v0 * v1) ^ 2 := by positivity
    have hdiff_sq : (R1_sq - R2_sq) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      have h := abs_le.mp hRdiff_ub
      nlinarith only [h.1, h.2]
    have hdot_sq : (u0 * v0 + u1 * v1) ^ 2 ≤ (1 / 89 + 9 / 4000 : ℝ) ^ 2 := by
      have h := abs_le.mp hdot_ub
      nlinarith only [h.1, h.2]
    linarith only [hA_id, hcross_nn, hdiff_sq, hdot_sq]
  have hd12_abs : |d1| ≤ 16 / 150 ∧ |d2| ≤ 16 / 150 := by
    have hBm : |d1 - d2| ≤ 18 / 100 := by rw [abs_le]; constructor <;> nlinarith only [hB_sq]
    have hAp : |d1 + d2| ≤ 1 / 30 := by rw [abs_le]; constructor <;> nlinarith only [hA_sq]
    have h1 := abs_le.mp hBm
    have h2 := abs_le.mp hAp
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hR_each_lo : 495 / 1000 ≤ R1_sq ∧ 495 / 1000 ≤ R2_sq := by
    have h := abs_le.mp hRdiff_ub
    constructor <;> linarith only [hRsum_lo, h.1, h.2]
  have hsq_min : (43 / 100 : ℝ) ^ 2 ≤ u0 ^ 2 ∧ (43 / 100 : ℝ) ^ 2 ≤ u1 ^ 2 ∧
      (43 / 100 : ℝ) ^ 2 ≤ v0 ^ 2 ∧ (43 / 100 : ℝ) ^ 2 ≤ v1 ^ 2 := by
    have hd1 := abs_le.mp hd12_abs.1
    have hd2 := abs_le.mp hd12_abs.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [d1, d2, R1_sq, R2_sq] at hd1 hd2 hR_each_lo ⊢ <;>
      linarith only [hR_each_lo.1, hR_each_lo.2, hd1.1, hd1.2, hd2.1, hd2.2]
  have hge_abs : ∀ x : ℝ, (43 / 100 : ℝ) ^ 2 ≤ x ^ 2 → 43 / 100 ≤ |x| := fun x hx => by
    by_contra hlt
    push Not at hlt
    have hab := abs_lt.mp hlt
    have hpos : 0 < (43 / 100 - x) * (43 / 100 + x) :=
      mul_pos (by linarith only [hab.2]) (by linarith only [hab.1])
    have hid : x ^ 2 + (43 / 100 - x) * (43 / 100 + x) = (43 / 100 : ℝ) ^ 2 := by ring
    linarith only [hx, hpos, hid]
  exact ⟨hge_abs u0 hsq_min.1, hge_abs u1 hsq_min.2.1,
    hge_abs v0 hsq_min.2.2.1, hge_abs v1 hsq_min.2.2.2, hdot_ub⟩

private lemma sq_mid_le_sum3 (a b c : ℝ) : b ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg a, sq_nonneg c]

private lemma fcDelta_bound_aux {p q r t y11 : ℝ}
    (h1 : (p - q) ^ 2 + (r - t) ^ 2 ≤ 105 / 10000) (h2 : y11 ^ 2 ≤ 1 / 4000) :
    ((-(p - q) + (r - t) - 2 * y11) / 8) ^ 2 ≤ (1 / 5) ^ 2 := by
  have h3 : (-(p - q) + (r - t) - 2 * y11) ^ 2 ≤ 3 * ((p - q) ^ 2 + (r - t) ^ 2 + 4 * y11 ^ 2) := by
    nlinarith [sq_nonneg ((p - q) + (r - t)), sq_nonneg ((p - q) - 2 * y11), sq_nonneg ((r - t) + 2 * y11)]
  linarith

private lemma fcDelta_pqrt (Y00 Y02 Y20 Y22 Y11 : ℝ) :
    -(Y00 + Y02) + (Y20 - Y22) - 2 * Y11 = -(Y00 - (-Y02)) + (Y20 - Y22) - 2 * Y11 := by ring

private lemma fcZSum_pqrt (Y00 Y02 Y20 Y22 : ℝ) :
    2 - (Y00 - Y02) - (Y20 + Y22) = 2 - (Y00 + (-Y02) + (Y20 + Y22)) := by ring

private lemma perm3_cs_from_mid (Y : Matrix (Fin 3) (Fin 3) ℝ) (M B : ℝ) (hB_nn : 0 ≤ B)
    (hz1_le : Y 1 0 ^ 2 + Y 1 1 ^ 2 + Y 1 2 ^ 2 ≤ 1 / 4000)
    (hcol_mid : Y 0 1 ^ 2 + Y 2 1 ^ 2 ≤ 9 / 2000)
    (hR1_le : Y 0 0 ^ 2 + (-Y 0 2) ^ 2 ≤ 1 / 2 + 1 / 4000)
    (hR2_le : Y 2 0 ^ 2 + Y 2 2 ^ 2 ≤ 1 / 2 + 1 / 4000)
    (hmid : (Y 0 0 * Y 2 2 - (-Y 0 2) * Y 2 0) ^ 2 ≤ M)
    (hB : (1 / 4000 : ℝ) * (2 * (9 / 2000) * (1 / 2 + 1 / 4000) + M) ≤ B ^ 2) :
    |Y.permanent| ≤ B := by
  set p := Y 0 0; set q := -Y 0 2; set r := Y 2 0; set t := Y 2 2
  set R1_sq := p ^ 2 + q ^ 2; set R2_sq := r ^ 2 + t ^ 2
  have hpe : Y.permanent = Y 1 0 * (Y 0 1 * t - q * Y 2 1) +
      Y 1 1 * (p * t - q * r) + Y 1 2 * (p * Y 2 1 + Y 0 1 * r) := by
    simp only [permanent_fin3, p, q, r, t]; ring
  have hcs := cs3_sq (Y 1 0) (Y 1 1) (Y 1 2)
    (Y 0 1 * t - q * Y 2 1) (p * t - q * r) (p * Y 2 1 + Y 0 1 * r)
  rw [← hpe] at hcs
  have ha : (Y 0 1 * t - q * Y 2 1) ^ 2 ≤ 2 * (Y 0 1 ^ 2 * t ^ 2 + q ^ 2 * Y 2 1 ^ 2) := by
    nlinarith only [sq_nonneg (Y 0 1 * t + q * Y 2 1)]
  have hc : (p * Y 2 1 + Y 0 1 * r) ^ 2 ≤ 2 * (p ^ 2 * Y 2 1 ^ 2 + Y 0 1 ^ 2 * r ^ 2) := by
    nlinarith only [sq_nonneg (p * Y 2 1 - Y 0 1 * r)]
  have hac : (Y 0 1 * t - q * Y 2 1) ^ 2 + (p * Y 2 1 + Y 0 1 * r) ^ 2 ≤
      2 * (9 / 2000) * (1 / 2 + 1 / 4000) := by
    have h01 : 2 * (Y 0 1 ^ 2 * R2_sq) ≤ 2 * (Y 0 1 ^ 2 * (1 / 2 + 1 / 4000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2_le (sq_nonneg _)) (by norm_num)
    have h21 : 2 * (Y 2 1 ^ 2 * R1_sq) ≤ 2 * (Y 2 1 ^ 2 * (1 / 2 + 1 / 4000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1_le (sq_nonneg _)) (by norm_num)
    have hring : 2 * (Y 0 1 ^ 2 * t ^ 2 + q ^ 2 * Y 2 1 ^ 2) +
        2 * (p ^ 2 * Y 2 1 ^ 2 + Y 0 1 ^ 2 * r ^ 2) =
        2 * (Y 0 1 ^ 2 * R2_sq) + 2 * (Y 2 1 ^ 2 * R1_sq) := by
      dsimp only [R1_sq, R2_sq]; ring
    linarith only [ha, hc, h01, h21, hring, hcol_mid]
  have hsum_rhs : (Y 0 1 * t - q * Y 2 1) ^ 2 + (p * t - q * r) ^ 2 +
      (p * Y 2 1 + Y 0 1 * r) ^ 2 ≤ 2 * (9 / 2000) * (1 / 2 + 1 / 4000) + M := by
    linarith only [hac, hmid]
  have hprod := mul_le_mul hz1_le hsum_rhs (by positivity) (by norm_num)
  have hper_sq : Y.permanent ^ 2 ≤ B ^ 2 := by linarith only [hcs, hprod, hB]
  rw [abs_le]; constructor <;> nlinarith only [hper_sq, hB_nn]

private lemma fourCycle_ball_pass2 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A)
    (ha_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 0 0) (ha_hi : walshZ A 0 0 ≤ 1 / 2 + 1 / 4000)
    (hc_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 2 2) (hc_hi : walshZ A 2 2 ≤ 1 / 2 + 1 / 4000)
    (hb_hi : walshZ A 1 1 ≤ 1 / 4000)
    (hC2_hi : ((walshY A).transpose * walshY A) 1 1 ≤ 9 / 2000)
    (hK_hi : walshK A ≤ 1 / 4000)
    (hbern : bernA2 A ≤ 0)
    (hu0_lo : 43 / 100 ≤ walshY A 0 0) (hu1_hi : walshY A 0 2 ≤ -(43 / 100))
    (hv0_lo : 43 / 100 ≤ walshY A 2 0) (hv1_lo : 43 / 100 ≤ walshY A 2 2) :
    fcZSum A ≤ 1 / 88 ∧ |fcDelta A| ≤ 1 / 5 := by
  set Y := walshY A
  set p := Y 0 0; set q := -Y 0 2; set r := Y 2 0; set t := Y 2 2
  have hp_lo : 43 / 100 ≤ p := hu0_lo
  have hq_lo : 43 / 100 ≤ q := by dsimp only [q]; linarith
  have hr_lo : 43 / 100 ≤ r := hv0_lo
  have ht_lo : 43 / 100 ≤ t := hv1_lo
  set R1_sq := p ^ 2 + q ^ 2
  set R2_sq := r ^ 2 + t ^ 2
  have hz0 : walshZ A 0 0 = p ^ 2 + Y 0 1 ^ 2 + q ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, p, q]; ring
  have hz1 : walshZ A 1 1 = Y 1 0 ^ 2 + Y 1 1 ^ 2 + Y 1 2 ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y]; ring
  have hz2 : walshZ A 2 2 = r ^ 2 + Y 2 1 ^ 2 + t ^ 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, r, t]; ring
  have hz1_nn : 0 ≤ walshZ A 1 1 := by rw [hz1]; positivity
  have hw1_eq : ((walshY A).transpose * walshY A) 1 1 = Y 0 1 ^ 2 + Y 1 1 ^ 2 + Y 2 1 ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y]; ring
  have hcol_mid : Y 0 1 ^ 2 + Y 2 1 ^ 2 ≤ 9 / 2000 := by
    have h := hC2_hi; rw [hw1_eq] at h; linarith only [h, sq_nonneg (Y 1 1)]
  have hR1_le : R1_sq ≤ 1 / 2 + 1 / 4000 := by
    linarith only [hz0, ha_hi, sq_nonneg (Y 0 1)]
  have hR2_le : R2_sq ≤ 1 / 2 + 1 / 4000 := by
    linarith only [hz2, hc_hi, sq_nonneg (Y 2 1)]
  have hRsum_lo : 1 - 1 / 2000 - 9 / 2000 ≤ R1_sq + R2_sq := by
    linarith only [hz0, hz2, ha_lo, hc_lo, hcol_mid]
  have hRsum_hi : R1_sq + R2_sq ≤ 1 + 1 / 2000 := by linarith only [hR1_le, hR2_le]
  have hRdiff_ub : |R1_sq - R2_sq| ≤ 1 / 200 := by
    rw [abs_le]
    have h01 : 0 ≤ Y 0 1 ^ 2 := sq_nonneg _
    have h21 : 0 ≤ Y 2 1 ^ 2 := sq_nonneg _
    constructor <;> linarith only [hz0, hz2, ha_lo, ha_hi, hc_lo, hc_hi, hcol_mid, h01, h21]
  have hdot_ub : |p * r - q * t| ≤ 1 / 89 + 9 / 4000 := by
    have hZ02 : walshZ A 0 2 = p * r + Y 0 1 * Y 2 1 - q * t := by
      simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Y, p, q, r, t]
      ring
    have hz02_sq : walshZ A 0 2 ^ 2 ≤ (1 / 89 : ℝ) ^ 2 := by
      have hk_def : walshK A = 2 * (walshZ A 0 1 ^ 2 + walshZ A 0 2 ^ 2 + walshZ A 1 2 ^ 2) := rfl
      have h01 : 0 ≤ walshZ A 0 1 ^ 2 := sq_nonneg _
      have h12 : 0 ≤ walshZ A 1 2 ^ 2 := sq_nonneg _
      linarith only [hK_hi, hk_def, h01, h12]
    have hZ02_abs : |walshZ A 0 2| ≤ 1 / 89 := by rw [abs_le]; constructor <;> nlinarith only [hz02_sq]
    have hcross : |Y 0 1 * Y 2 1| ≤ 9 / 4000 := by
      rw [abs_le]; constructor <;> nlinarith only [hcol_mid, sq_nonneg (Y 0 1 + Y 2 1), sq_nonneg (Y 0 1 - Y 2 1)]
    have hid : p * r - q * t = walshZ A 0 2 - Y 0 1 * Y 2 1 := by linarith only [hZ02]
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add hZ02_abs hcross)
  set Q_core := p ^ 2 * q ^ 2 + r ^ 2 * t ^ 2 + p ^ 2 * r ^ 2 + q ^ 2 * t ^ 2
  have hQ_tiny : Qmat Y - Q_core ≤
      (9 / 2000) * (1 / 2 + 1 / 4000) + (1 / 4000) ^ 2 / 3 +
        (1 / 4000) * (1 + 1 / 2000) + (9 / 2000) ^ 2 / 3 := by
    have hQ_id : Qmat Y - Q_core =
        (Y 0 1 ^ 2 * R1_sq + Y 2 1 ^ 2 * R2_sq) +
        (Y 1 0 ^ 2 * Y 1 1 ^ 2 + Y 1 0 ^ 2 * Y 1 2 ^ 2 + Y 1 1 ^ 2 * Y 1 2 ^ 2) +
        (Y 1 0 ^ 2 * (p ^ 2 + r ^ 2) + Y 1 2 ^ 2 * (q ^ 2 + t ^ 2)) +
        (Y 0 1 ^ 2 * Y 1 1 ^ 2 + Y 0 1 ^ 2 * Y 2 1 ^ 2 + Y 1 1 ^ 2 * Y 2 1 ^ 2) := by
      simp only [Qmat, Qrow, Qcol, Fin.sum_univ_three, Y, Q_core, R1_sq, R2_sq, p, q, r, t]
      ring
    have ht1 : Y 0 1 ^ 2 * R1_sq + Y 2 1 ^ 2 * R2_sq ≤ (9 / 2000) * (1 / 2 + 1 / 4000) := by
      have h1 : Y 0 1 ^ 2 * R1_sq ≤ Y 0 1 ^ 2 * (1 / 2 + 1 / 4000) :=
        mul_le_mul_of_nonneg_left hR1_le (sq_nonneg _)
      have h2 : Y 2 1 ^ 2 * R2_sq ≤ Y 2 1 ^ 2 * (1 / 2 + 1 / 4000) :=
        mul_le_mul_of_nonneg_left hR2_le (sq_nonneg _)
      linarith only [h1, h2, hcol_mid]
    have ht2 : Y 1 0 ^ 2 * Y 1 1 ^ 2 + Y 1 0 ^ 2 * Y 1 2 ^ 2 + Y 1 1 ^ 2 * Y 1 2 ^ 2 ≤
        (1 / 4000) ^ 2 / 3 := by
      have h1 := prod_three_sq_sum_le (Y 1 0 ^ 2) (Y 1 1 ^ 2) (Y 1 2 ^ 2)
      rw [← hz1] at h1
      nlinarith only [h1, hz1_nn, hb_hi]
    have ht3 : Y 1 0 ^ 2 * (p ^ 2 + r ^ 2) + Y 1 2 ^ 2 * (q ^ 2 + t ^ 2) ≤
        (1 / 4000) * (1 + 1 / 2000) := by
      have hpr : p ^ 2 + r ^ 2 ≤ 1 + 1 / 2000 := by linarith only [hRsum_hi, sq_nonneg q, sq_nonneg t]
      have hqt : q ^ 2 + t ^ 2 ≤ 1 + 1 / 2000 := by linarith only [hRsum_hi, sq_nonneg p, sq_nonneg r]
      have h1 : Y 1 0 ^ 2 * (p ^ 2 + r ^ 2) ≤ Y 1 0 ^ 2 * (1 + 1 / 2000) :=
        mul_le_mul_of_nonneg_left hpr (sq_nonneg _)
      have h2 : Y 1 2 ^ 2 * (q ^ 2 + t ^ 2) ≤ Y 1 2 ^ 2 * (1 + 1 / 2000) :=
        mul_le_mul_of_nonneg_left hqt (sq_nonneg _)
      have h1012 : Y 1 0 ^ 2 + Y 1 2 ^ 2 ≤ 1 / 4000 := by linarith only [hz1, hb_hi, sq_nonneg (Y 1 1)]
      nlinarith only [h1, h2, h1012]
    have ht4 : Y 0 1 ^ 2 * Y 1 1 ^ 2 + Y 0 1 ^ 2 * Y 2 1 ^ 2 + Y 1 1 ^ 2 * Y 2 1 ^ 2 ≤
        (9 / 2000) ^ 2 / 3 := by
      have h1 := prod_three_sq_sum_le (Y 0 1 ^ 2) (Y 1 1 ^ 2) (Y 2 1 ^ 2)
      rw [← hw1_eq] at h1
      have hw1_nn : 0 ≤ ((walshY A).transpose * walshY A) 1 1 := by rw [hw1_eq]; positivity
      nlinarith only [h1, hw1_nn, hC2_hi]
    linarith only [hQ_id, ht1, ht2, ht3, ht4]
  have hs_lo : 1 - 1 / 2000 ≤ walshS A := by rw [walshS_eq_trace_Z]; linarith only [ha_lo, hc_lo, hz1_nn]
  have hu_lo : 2 * (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshU A := by
    have hu_ge : walshZ A 0 0 ^ 2 + walshZ A 2 2 ^ 2 ≤ walshU A := by
      simp only [walshU, frobNormSq, Fin.sum_univ_three]
      linarith only [sq_nonneg (walshZ A 0 1), sq_nonneg (walshZ A 0 2),
        sq_nonneg (walshZ A 1 0), sq_nonneg (walshZ A 1 1),
        sq_nonneg (walshZ A 1 2), sq_nonneg (walshZ A 2 0),
        sq_nonneg (walshZ A 2 1)]
    have ha_sq : (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshZ A 0 0 ^ 2 := by nlinarith only [ha_lo]
    have hc_sq : (1 / 2 - 1 / 4000 : ℝ) ^ 2 ≤ walshZ A 2 2 ^ 2 := by nlinarith only [hc_lo]
    linarith only [hu_ge, ha_sq, hc_sq]
  -- Pass 1 permanent bound for B^2, A^2 (same 9/1000 bound gives B^2 <= (18/100)^2, A^2 <= 8/10000)
  have hper1 : |Y.permanent| ≤ 9 / 1000 := by
    have hmid : (p * t - q * r) ^ 2 ≤ (1 / 2 + 1 / 4000 : ℝ) ^ 2 := by
      have h1 : (p * t - q * r) ^ 2 ≤ R1_sq * R2_sq := by
        dsimp only [R1_sq, R2_sq]; nlinarith only [sq_nonneg (p * r + q * t)]
      have hR1_nn : 0 ≤ R1_sq := by dsimp only [R1_sq]; positivity
      have hR2_nn : 0 ≤ R2_sq := by dsimp only [R2_sq]; positivity
      nlinarith only [h1, hR1_le, hR2_le, hR1_nn, hR2_nn]
    exact perm3_cs_from_mid Y ((1 / 2 + 1 / 4000 : ℝ) ^ 2) (9 / 1000) (by norm_num)
      (hz1 ▸ hb_hi) hcol_mid hR1_le hR2_le hmid (by norm_num)
  set d1 := p ^ 2 - q ^ 2
  set d2 := r ^ 2 - t ^ 2
  have hB_id : (d1 - d2) ^ 2 = (R1_sq + R2_sq) ^ 2 - 4 * Q_core := by
    dsimp only [d1, d2, R1_sq, R2_sq, Q_core]; ring
  have hA_id : (d1 + d2) ^ 2 + 4 * (p * q - r * t) ^ 2 =
      (R1_sq - R2_sq) ^ 2 + 4 * (p * r - q * t) ^ 2 := by
    dsimp only [d1, d2, R1_sq, R2_sq]; ring
  have hA_sq : (d1 + d2) ^ 2 ≤ 8 / 10000 := by
    have hcross_nn : 0 ≤ 4 * (p * q - r * t) ^ 2 := by positivity
    have hdiff_sq : (R1_sq - R2_sq) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      have h := abs_le.mp hRdiff_ub; nlinarith only [h.1, h.2]
    have hdot_sq : (p * r - q * t) ^ 2 ≤ (1 / 89 + 9 / 4000 : ℝ) ^ 2 := by
      have h := abs_le.mp hdot_ub; nlinarith only [h.1, h.2]
    linarith only [hA_id, hcross_nn, hdiff_sq, hdot_sq]
  have hB1_sq : (d1 - d2) ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
    have hbe := bernA2_eq hA
    have hs_sq : (1 - 1 / 2000 : ℝ) ^ 2 ≤ walshS A ^ 2 := by nlinarith only [hs_lo]
    have hper_lo : -(9 / 1000 : ℝ) ≤ Y.permanent := (abs_le.mp hper1).1
    have hsum_sq : (R1_sq + R2_sq) ^ 2 ≤ (1 + 1 / 2000 : ℝ) ^ 2 := by
      have hnn : 0 ≤ R1_sq + R2_sq := by linarith only [hRsum_lo]
      nlinarith only [hRsum_hi, hnn]
    linarith only [hB_id, hbe, hbern, hs_lo, hs_sq, hu_lo, hper_lo, hQ_tiny, hsum_sq]
  have hmid_ub : |p * t - q * r| ≤ 1 / 8 := by
    have h4id : 4 * (p ^ 2 * t ^ 2 - q ^ 2 * r ^ 2) =
        (d1 - d2) * (R1_sq + R2_sq) + (d1 + d2) * (R2_sq - R1_sq) := by
      dsimp only [d1, d2, R1_sq, R2_sq]; ring
    have hB_abs : |d1 - d2| ≤ 18 / 100 := by rw [abs_le]; constructor <;> nlinarith only [hB1_sq]
    have hA_abs : |d1 + d2| ≤ 1 / 30 := by rw [abs_le]; constructor <;> nlinarith only [hA_sq]
    have hnum1 : |(d1 - d2) * (R1_sq + R2_sq)| ≤ (18 / 100) * (1 + 1 / 2000) := by
      rw [abs_mul]
      exact mul_le_mul hB_abs (by rw [abs_of_nonneg (by linarith only [hRsum_lo])]; exact hRsum_hi)
        (abs_nonneg _) (by norm_num)
    have hnum2 : |(d1 + d2) * (R2_sq - R1_sq)| ≤ (1 / 30) * (1 / 200) := by
      rw [abs_mul, abs_sub_comm R2_sq R1_sq]
      exact mul_le_mul hA_abs hRdiff_ub (abs_nonneg _) (by norm_num)
    have hnum : 4 * |p ^ 2 * t ^ 2 - q ^ 2 * r ^ 2| ≤
        (18 / 100) * (1 + 1 / 2000) + (1 / 30) * (1 / 200) := by
      have h := abs_add_le ((d1 - d2) * (R1_sq + R2_sq)) ((d1 + d2) * (R2_sq - R1_sq))
      rw [← h4id, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
      linarith only [h, hnum1, hnum2]
    have hden : 2 * (43 / 100 : ℝ) ^ 2 ≤ p * t + q * r := by nlinarith only [hp_lo, hq_lo, hr_lo, ht_lo]
    have hfac : |p ^ 2 * t ^ 2 - q ^ 2 * r ^ 2| = |p * t - q * r| * (p * t + q * r) := by
      rw [show p ^ 2 * t ^ 2 - q ^ 2 * r ^ 2 = (p * t - q * r) * (p * t + q * r) by ring,
        abs_mul, abs_of_pos (show 0 < p * t + q * r by linarith only [hden])]
    rw [hfac] at hnum
    have hmult : 4 * (|p * t - q * r| * (2 * (43 / 100 : ℝ) ^ 2)) ≤
        4 * (|p * t - q * r| * (p * t + q * r)) := by
      have := mul_le_mul_of_nonneg_left hden (abs_nonneg (p * t - q * r))
      linarith only [this]
    linarith only [hnum, hmult]
  -- Pass 2 permanent bound <= 1/380
  have hper2 : |Y.permanent| ≤ 1 / 380 := by
    have hmid : (p * t - q * r) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have h := abs_le.mp hmid_ub; nlinarith only [h.1, h.2]
    exact perm3_cs_from_mid Y ((1 / 8 : ℝ) ^ 2) (1 / 380) (by norm_num)
      (hz1 ▸ hb_hi) hcol_mid hR1_le hR2_le hmid (by norm_num)
  have hB2_sq : (d1 - d2) ^ 2 ≤ 172 / 10000 := by
    have hbe := bernA2_eq hA
    have hs_sq : (1 - 1 / 2000 : ℝ) ^ 2 ≤ walshS A ^ 2 := by nlinarith only [hs_lo]
    have hper_lo : -(1 / 380 : ℝ) ≤ Y.permanent := (abs_le.mp hper2).1
    have hsum_sq : (R1_sq + R2_sq) ^ 2 ≤ (1 + 1 / 2000 : ℝ) ^ 2 := by
      have hnn : 0 ≤ R1_sq + R2_sq := by linarith only [hRsum_lo]
      nlinarith only [hRsum_hi, hnn]
    linarith only [hB_id, hbe, hbern, hs_lo, hs_sq, hu_lo, hper_lo, hQ_tiny, hsum_sq]
  have hd_sq_sum : d1 ^ 2 + d2 ^ 2 ≤ (172 / 10000 + 8 / 10000) / 2 := by
    have hid : d1 ^ 2 + d2 ^ 2 = ((d1 - d2) ^ 2 + (d1 + d2) ^ 2) / 2 := by ring
    linarith only [hid, hB2_sq, hA_sq]
  have hR_each_lo : 495 / 1000 ≤ R1_sq ∧ 495 / 1000 ≤ R2_sq := by
    have h := abs_le.mp hRdiff_ub
    constructor <;> linarith only [hRsum_lo, h.1, h.2]
  have hpq_sq : 8648 / 10000 ≤ (p + q) ^ 2 := by
    have h1 : 2 * (43 / 100 : ℝ) ^ 2 ≤ 2 * p * q := by nlinarith only [hp_lo, hq_lo]
    have h2 : (p + q) ^ 2 = R1_sq + 2 * p * q := by dsimp only [R1_sq]; ring
    linarith only [hR_each_lo.1, h1, h2]
  have hrt_sq : 8648 / 10000 ≤ (r + t) ^ 2 := by
    have h1 : 2 * (43 / 100 : ℝ) ^ 2 ≤ 2 * r * t := by nlinarith only [hr_lo, ht_lo]
    have h2 : (r + t) ^ 2 = R2_sq + 2 * r * t := by dsimp only [R2_sq]; ring
    linarith only [hR_each_lo.2, h1, h2]
  have hdiff_sq_ub : (p - q) ^ 2 + (r - t) ^ 2 ≤ 105 / 10000 := by
    have hd1_eq : d1 ^ 2 = (p + q) ^ 2 * (p - q) ^ 2 := by dsimp only [d1]; ring
    have hd2_eq : d2 ^ 2 = (r + t) ^ 2 * (r - t) ^ 2 := by dsimp only [d2]; ring
    have h1 : (8648 / 10000 : ℝ) * (p - q) ^ 2 ≤ d1 ^ 2 := by
      rw [hd1_eq]; exact mul_le_mul_of_nonneg_right hpq_sq (sq_nonneg _)
    have h2 : (8648 / 10000 : ℝ) * (r - t) ^ 2 ≤ d2 ^ 2 := by
      rw [hd2_eq]; exact mul_le_mul_of_nonneg_right hrt_sq (sq_nonneg _)
    linarith only [hd_sq_sum, h1, h2]
  have hfcDelta : |fcDelta A| ≤ 1 / 5 := by
    have hY11 : Y 1 1 ^ 2 ≤ 1 / 4000 :=
      le_trans (show Y 1 1 ^ 2 ≤ walshZ A 1 1 by
        rw [hz1]; exact sq_mid_le_sum3 (Y 1 0) (Y 1 1) (Y 1 2)) hb_hi
    have hdsq : fcDelta A ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [fcDelta_eq_walsh hA]
      have hdel := fcDelta_pqrt (Y 0 0) (Y 0 2) (Y 2 0) (Y 2 2) (Y 1 1)
      have haux := fcDelta_bound_aux hdiff_sq_ub hY11
      change ((-(Y 0 0 + Y 0 2) + (Y 2 0 - Y 2 2) - 2 * Y 1 1) / 8) ^ 2 ≤ (1 / 5) ^ 2
      rw [hdel]
      exact haux
    rw [abs_le]; constructor <;> nlinarith only [hdsq]
  have hfcZSum : fcZSum A ≤ 1 / 88 := by
    rw [fcZSum_eq_walsh hA]
    have hsum_id := fcZSum_pqrt (Y 0 0) (Y 0 2) (Y 2 0) (Y 2 2)
    rw [hsum_id]
    have hsum_sq_lo : 2 * (1 - 1 / 2000 - 9 / 2000 : ℝ) - 105 / 10000 ≤
        (p + q) ^ 2 + (r + t) ^ 2 := by
      have hid : (p + q) ^ 2 + (r + t) ^ 2 = 2 * (R1_sq + R2_sq) - ((p - q) ^ 2 + (r - t) ^ 2) := by
        dsimp only [R1_sq, R2_sq]; ring
      linarith only [hid, hRsum_lo, hdiff_sq_ub]
    have hxy_diff : |(p + q) - (r + t)| ≤ (2 * (1 / 200 : ℝ) + 105 / 10000) / (43 / 25) := by
      have hsq_id : (p + q) ^ 2 - (r + t) ^ 2 = 2 * (R1_sq - R2_sq) - (p - q) ^ 2 + (r - t) ^ 2 := by
        dsimp only [R1_sq, R2_sq]; ring
      have hnum_ub : |(p + q) ^ 2 - (r + t) ^ 2| ≤ 2 * (1 / 200 : ℝ) + 105 / 10000 := by
        rw [hsq_id]
        have h1 := abs_le.mp hRdiff_ub
        have hpq2 : 0 ≤ (p - q) ^ 2 := sq_nonneg _
        have hrt2 : 0 ≤ (r - t) ^ 2 := sq_nonneg _
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hpq2, hrt2, hdiff_sq_ub]
      have hden : (43 / 25 : ℝ) ≤ p + q + (r + t) := by linarith only [hp_lo, hq_lo, hr_lo, ht_lo]
      have hfac : |(p + q) ^ 2 - (r + t) ^ 2| = |(p + q) - (r + t)| * (p + q + (r + t)) := by
        rw [show (p + q) ^ 2 - (r + t) ^ 2 = ((p + q) - (r + t)) * (p + q + (r + t)) by ring,
          abs_mul, abs_of_pos (show 0 < p + q + (r + t) by linarith only [hden])]
      rw [hfac] at hnum_ub
      have hmult : |(p + q) - (r + t)| * (43 / 25 : ℝ) ≤
          |(p + q) - (r + t)| * (p + q + (r + t)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      linarith only [hnum_ub, hmult]
    have hxy_sq : ((p + q) - (r + t)) ^ 2 ≤ ((2 * (1 / 200 : ℝ) + 105 / 10000) / (43 / 25)) ^ 2 := by
      have h := abs_le.mp hxy_diff; nlinarith only [h.1, h.2]
    have htot_sq : (2 - 1 / 88 : ℝ) ^ 2 ≤ (p + q + (r + t)) ^ 2 := by
      have hid : (p + q + (r + t)) ^ 2 = 2 * ((p + q) ^ 2 + (r + t) ^ 2) - ((p + q) - (r + t)) ^ 2 := by
        ring
      linarith only [hid, hsum_sq_lo, hxy_sq]
    have htot_lo : 2 - 1 / 88 ≤ p + q + (r + t) := by nlinarith only [htot_sq, hp_lo, hq_lo, hr_lo, ht_lo]
    linarith only [htot_lo]
  exact ⟨hfcZSum, hfcDelta⟩

/-- **Lemma L7 (4-cycle `ε = 1/4000` ball reduction):**
If `A ∈ Ω_4` has sorted `Z`-diagonal eigenvalues `c ≤ b ≤ a` satisfying
`a ≤ 1/2 + 1/4000`, `1/2 - 1/4000 ≤ b`, `c ≤ 1/4000`, and off-diagonal energy `K ≤ 1/4000`,
then `0 ≤ bernA2 A` and `bernA2 A = 0 ↔ IsFourCycleMidpoint A`. -/
theorem fourCycle_ball_bernA2_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (_h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hb_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 1 1) (ha_hi : walshZ A 0 0 ≤ 1 / 2 + 1 / 4000)
    (hc_hi : walshZ A 2 2 ≤ 1 / 4000) (hK_hi : walshK A ≤ 1 / 4000) :
    0 ≤ bernA2 A ∧ (bernA2 A = 0 ↔ IsFourCycleMidpoint A) := by
  by_cases hneg : 0 < bernA2 A
  · refine ⟨hneg.le, ⟨fun h0 => absurd h0 hneg.ne', fun hM => ?_⟩⟩
    exact absurd (bernA2_eq_zero_of_fourCycleMidpoint hM).1 hneg.ne'
  push Not at hneg
  -- Step 1: sort columns of Y so column 2 has minimal squared norm <= 9/2000
  set W0 := (walshY A).transpose * walshY A
  let τ : Equiv.Perm (Fin 3) :=
    if W0 2 2 ≤ W0 0 0 ∧ W0 2 2 ≤ W0 1 1 then Equiv.refl (Fin 3)
    else if W0 1 1 ≤ W0 0 0 ∧ W0 1 1 ≤ W0 2 2 then Equiv.swap 1 2
    else Equiv.swap 0 2
  set A1 := A.submatrix (1 : Equiv.Perm (Fin 4)) (liftPerm3 τ)
  have hA1 : IsDoublyStochastic A1 :=
    isDoublyStochastic_submatrix_perm hA (1 : Equiv.Perm (Fin 4)) (liftPerm3 τ)
  have h1_id : ⇑(liftPerm3 (Equiv.refl (Fin 3))) = (id : Fin 4 → Fin 4) := by
    ext x; fin_cases x <;> rfl
  have hY1 : walshY A1 = (walshY A).submatrix id τ := by
    have h := walshY_submatrix_liftPerm3 A (Equiv.refl (Fin 3)) τ
    rw [h1_id] at h
    simpa [A1, Equiv.Perm.coe_one] using h
  have hZ1 : walshZ A1 = walshZ A := walshZ_submatrix_id_liftPerm3 A τ
  have hK1 : walshK A1 = walshK A := walshK_submatrix_id_liftPerm3 A τ
  have hS1 : walshS A1 = walshS A := walshS_submatrix_perm hA (1 : Equiv.Perm (Fin 4)) (liftPerm3 τ)
  have hB1 : bernA2 A1 = bernA2 A := bernA2_submatrix_perm hA (1 : Equiv.Perm (Fin 4)) (liftPerm3 τ)
  have hC_min : ((walshY A1).transpose * walshY A1) 2 2 ≤ ((walshY A1).transpose * walshY A1) 0 0 ∧
      ((walshY A1).transpose * walshY A1) 2 2 ≤ ((walshY A1).transpose * walshY A1) 1 1 := by
    have hW1 : ∀ j : Fin 3, ((walshY A1).transpose * walshY A1) j j = W0 (τ j) (τ j) := fun j => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hY1, Matrix.submatrix_apply, id_eq, W0]
    rw [hW1 2, hW1 0, hW1 1]
    dsimp only [τ]
    split_ifs with c1 c2
    · exact c1
    · have ht0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      have ht1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      have ht2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
      rw [ht0, ht1, ht2]; exact ⟨c2.1, c2.2⟩
    · have ht0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
      have ht1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
      have ht2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
      rw [ht0, ht1, ht2]
      constructor
      · by_contra hgt; push Not at hgt
        by_cases h21' : W0 2 2 ≤ W0 1 1
        · exact c1 ⟨hgt.le, h21'⟩
        · push Not at h21'
          exact c2 ⟨(h21'.trans hgt).le, h21'.le⟩
      · by_contra hgt; push Not at hgt
        by_cases h12' : W0 1 1 ≤ W0 2 2
        · exact c2 ⟨hgt.le, h12'⟩
        · push Not at h12'
          exact c1 ⟨(h12'.trans hgt).le, h12'.le⟩
  have hz2_nn : 0 ≤ walshZ A 2 2 := by
    simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hs_lo : 1 - 1 / 2000 ≤ walshS A1 := by
    rw [hS1, walshS_eq_trace_Z]; linarith only [h10, hb_lo, hz2_nn]
  have hs_hi : walshS A1 ≤ 1 + 3 / 4000 := by
    rw [hS1, walshS_eq_trace_Z]; linarith only [h10, ha_hi, hc_hi]
  have hC2_le : ((walshY A1).transpose * walshY A1) 2 2 ≤ 9 / 2000 :=
    fourCycle_ball_col_min_le hA1 hs_lo hs_hi
      (by rw [hZ1]; linarith only [hb_lo, h10]) (by rw [hZ1]; linarith only [ha_hi])
      (by rw [hZ1]; linarith only [hb_lo]) (by rw [hZ1]; linarith only [h10, ha_hi])
      (by rw [hZ1]; exact hc_hi) (by rw [hB1]; exact hneg) hC_min.1 hC_min.2
  -- Step 2: swap indices 1 <-> 2 on rows and cols via swap12 to align active 2x2 block to {0,2}x{0,2}
  let σ12 : Equiv.Perm (Fin 4) := liftPerm3 (Equiv.swap (1 : Fin 3) 2)
  set A2 := A1.submatrix σ12 σ12
  have hA2 : IsDoublyStochastic A2 := isDoublyStochastic_submatrix_perm hA1 σ12 σ12
  have hB2 : bernA2 A2 = bernA2 A := by
    rw [bernA2_submatrix_perm hA1 σ12 σ12, hB1]
  have hY2 : walshY A2 = (walshY A1).submatrix (Equiv.swap 1 2) (Equiv.swap 1 2) :=
    walshY_submatrix_liftPerm3 A1 (Equiv.swap 1 2) (Equiv.swap 1 2)
  have hZ2_sub : ∀ i j : Fin 3, walshZ A2 i j =
      walshZ A ((Equiv.swap (1 : Fin 3) 2) i) ((Equiv.swap (1 : Fin 3) 2) j) := fun i j => by
    have hA2_split : A2 = (A1.submatrix σ12 id).submatrix id σ12 := by ext r c; rfl
    rw [hA2_split, walshZ_submatrix_id_liftPerm3, walshZ_submatrix_liftPerm3_id, hZ1]
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have ha2_lo : 1 / 2 - 1 / 4000 ≤ walshZ A2 0 0 := by rw [hZ2_sub, hs0]; linarith only [hb_lo, h10]
  have ha2_hi : walshZ A2 0 0 ≤ 1 / 2 + 1 / 4000 := by rw [hZ2_sub, hs0]; exact ha_hi
  have hc2_lo : 1 / 2 - 1 / 4000 ≤ walshZ A2 2 2 := by rw [hZ2_sub, hs2]; exact hb_lo
  have hc2_hi : walshZ A2 2 2 ≤ 1 / 2 + 1 / 4000 := by rw [hZ2_sub, hs2]; linarith only [h10, ha_hi]
  have hb2_hi : walshZ A2 1 1 ≤ 1 / 4000 := by rw [hZ2_sub, hs1]; exact hc_hi
  have hK2_hi : walshK A2 ≤ 1 / 4000 := by
    have hA2_split : A2 = (A1.submatrix σ12 id).submatrix id σ12 := by ext r c; rfl
    rw [hA2_split, walshK_submatrix_id_liftPerm3, walshK_submatrix_swap12_id, hK1]
    exact hK_hi
  have hC2_2 : ((walshY A2).transpose * walshY A2) 1 1 ≤ 9 / 2000 := by
    have heq : ((walshY A2).transpose * walshY A2) 1 1 =
        ((walshY A1).transpose * walshY A1) 2 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hY2, Matrix.submatrix_apply, hs1]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hs0, hs1, hs2]
      ring
    rw [heq]; exact hC2_le
  have hlb2 := fourCycle_ball_entry_lb hA2 ha2_lo ha2_hi hc2_lo hc2_hi hb2_hi hC2_2 hK2_hi
    (by rw [hB2]; exact hneg)
  -- Step 3: V4 sign normalization
  set A3 := if 0 < walshY A2 0 0 * walshY A2 0 2 then
    A2.submatrix (1 : Equiv.Perm (Fin 4)) fcV1 else A2
  have hA3 : IsDoublyStochastic A3 := by
    dsimp only [A3]; split_ifs
    · exact isDoublyStochastic_submatrix_perm hA2 (1 : Equiv.Perm (Fin 4)) fcV1
    · exact hA2
  have hZ3 : walshZ A3 = walshZ A2 := by
    dsimp only [A3]; split_ifs
    · exact walshZ_submatrix_id_fcV1 A2
    · rfl
  have hK3 : walshK A3 = walshK A2 := by simp only [walshK, hZ3]
  have hB3 : bernA2 A3 = bernA2 A := by
    dsimp only [A3]; split_ifs
    · rw [bernA2_submatrix_perm hA2 (1 : Equiv.Perm (Fin 4)) fcV1, hB2]
    · exact hB2
  have hC3 : ((walshY A3).transpose * walshY A3) 1 1 = ((walshY A2).transpose * walshY A2) 1 1 := by
    dsimp only [A3]; split_ifs
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.coe_one, walshY_submatrix_id_fcV1]
      norm_num [Fin.ext_iff]
    · rfl
  have hY3_abs : 43 / 100 ≤ |walshY A3 0 0| ∧ 43 / 100 ≤ |walshY A3 0 2| ∧
      43 / 100 ≤ |walshY A3 2 0| ∧ 43 / 100 ≤ |walshY A3 2 2| ∧
      walshY A3 0 0 * walshY A3 0 2 < 0 ∧
      |walshY A3 0 0 * walshY A3 2 0 + walshY A3 0 2 * walshY A3 2 2| ≤ 1 / 89 + 9 / 4000 := by
    dsimp only [A3]
    split_ifs with hpos
    · simp only [Equiv.Perm.coe_one, walshY_submatrix_id_fcV1, ↓reduceIte,
        if_neg (by decide : (2 : Fin 3) ≠ 0), mul_neg, mul_one, abs_neg]
      refine ⟨hlb2.1, hlb2.2.1, hlb2.2.2.1, hlb2.2.2.2.1, by nlinarith only [hpos], ?_⟩
      simp only [neg_mul, neg_neg]
      exact hlb2.2.2.2.2
    · push Not at hpos
      have hne : walshY A2 0 0 * walshY A2 0 2 ≠ 0 := by
        intro hz
        rcases mul_eq_zero.mp hz with h0 | h0
        · have : |walshY A2 0 0| = 0 := by rw [h0, abs_zero]
          linarith only [this, hlb2.1]
        · have : |walshY A2 0 2| = 0 := by rw [h0, abs_zero]
          linarith only [this, hlb2.2.1]
      exact ⟨hlb2.1, hlb2.2.1, hlb2.2.2.1, hlb2.2.2.2.1, lt_of_le_of_ne hpos hne, hlb2.2.2.2.2⟩
  set A4 := if walshY A3 0 0 < 0 then A3.submatrix fcV3 (1 : Equiv.Perm (Fin 4)) else A3
  have hA4 : IsDoublyStochastic A4 := by
    dsimp only [A4]; split_ifs
    · exact isDoublyStochastic_submatrix_perm hA3 fcV3 (1 : Equiv.Perm (Fin 4))
    · exact hA3
  have hZ4_diag : ∀ i : Fin 3, walshZ A4 i i = walshZ A2 i i := fun i => by
    dsimp only [A4]; split_ifs
    · rw [show A3.submatrix fcV3 ⇑(1 : Equiv.Perm (Fin 4)) = A3.submatrix fcV3 id from rfl,
        walshZ_submatrix_fcV3_id]
      split_ifs <;> simp [hZ3]
    · simp [hZ3]
  have hK4 : walshK A4 = walshK A2 := by
    dsimp only [A4]; split_ifs
    · rw [show A3.submatrix fcV3 ⇑(1 : Equiv.Perm (Fin 4)) = A3.submatrix fcV3 id from rfl,
        walshK_submatrix_fcV3_id, hK3]
    · exact hK3
  have hB4 : bernA2 A4 = bernA2 A := by
    dsimp only [A4]; split_ifs
    · rw [bernA2_submatrix_perm hA3 fcV3 (1 : Equiv.Perm (Fin 4)), hB3]
    · exact hB3
  have hC4 : ((walshY A4).transpose * walshY A4) 1 1 = ((walshY A2).transpose * walshY A2) 1 1 := by
    dsimp only [A4]; split_ifs
    · rw [← hC3]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.coe_one,
        walshY_submatrix_fcV3_id, Fin.sum_univ_three]
      norm_num [Fin.ext_iff]
    · exact hC3
  have hu_sgn : 43 / 100 ≤ walshY A4 0 0 ∧ walshY A4 0 2 ≤ -(43 / 100) ∧
      43 / 100 ≤ |walshY A4 2 0| ∧ 43 / 100 ≤ |walshY A4 2 2| ∧
      |walshY A4 0 0 * walshY A4 2 0 + walshY A4 0 2 * walshY A4 2 2| ≤ 1 / 89 + 9 / 4000 := by
    dsimp only [A4]
    split_ifs with hneg0
    · simp only [Equiv.Perm.coe_one, walshY_submatrix_fcV3_id,
        if_neg (by decide : (0 : Fin 3) ≠ 2), ↓reduceIte, neg_mul, one_mul]
      have h00 : 43 / 100 ≤ -walshY A3 0 0 := by
        have := abs_of_neg hneg0; linarith only [this, hY3_abs.1]
      have h02_pos : 0 < walshY A3 0 2 := by nlinarith only [hneg0, hY3_abs.2.2.2.2.1]
      have h02 : -walshY A3 0 2 ≤ -(43 / 100) := by
        have := abs_of_pos h02_pos; linarith only [this, hY3_abs.2.1]
      refine ⟨h00, h02, hY3_abs.2.2.1, hY3_abs.2.2.2.1, ?_⟩
      rw [← neg_add, abs_neg]
      exact hY3_abs.2.2.2.2.2
    · push Not at hneg0
      have h00_pos : 0 < walshY A3 0 0 := by
        by_contra h0; push Not at h0
        have : walshY A3 0 0 = 0 := le_antisymm h0 hneg0
        have : |walshY A3 0 0| = 0 := by rw [this, abs_zero]
        linarith only [this, hY3_abs.1]
      have h00 : 43 / 100 ≤ walshY A3 0 0 := by
        have := abs_of_pos h00_pos; linarith only [this, hY3_abs.1]
      have h02_neg : walshY A3 0 2 < 0 := by nlinarith only [h00_pos, hY3_abs.2.2.2.2.1]
      have h02 : walshY A3 0 2 ≤ -(43 / 100) := by
        have := abs_of_neg h02_neg; linarith only [this, hY3_abs.2.1]
      exact ⟨h00, h02, hY3_abs.2.2.1, hY3_abs.2.2.2.1, hY3_abs.2.2.2.2.2⟩
  set A5 := if walshY A4 2 0 < 0 then A4.submatrix fcV1 (1 : Equiv.Perm (Fin 4)) else A4
  have hA5 : IsDoublyStochastic A5 := by
    dsimp only [A5]; split_ifs
    · exact isDoublyStochastic_submatrix_perm hA4 fcV1 (1 : Equiv.Perm (Fin 4))
    · exact hA4
  have hZ5_diag : ∀ i : Fin 3, walshZ A5 i i = walshZ A2 i i := fun i => by
    dsimp only [A5]; split_ifs
    · rw [show A4.submatrix fcV1 ⇑(1 : Equiv.Perm (Fin 4)) = A4.submatrix fcV1 id from rfl,
        walshZ_submatrix_fcV1_id]
      split_ifs <;> simp [hZ4_diag]
    · exact hZ4_diag i
  have hK5 : walshK A5 = walshK A2 := by
    dsimp only [A5]; split_ifs
    · rw [show A4.submatrix fcV1 ⇑(1 : Equiv.Perm (Fin 4)) = A4.submatrix fcV1 id from rfl,
        walshK_submatrix_fcV1_id, hK4]
    · exact hK4
  have hB5 : bernA2 A5 = bernA2 A := by
    dsimp only [A5]; split_ifs
    · rw [bernA2_submatrix_perm hA4 fcV1 (1 : Equiv.Perm (Fin 4)), hB4]
    · exact hB4
  have hC5 : ((walshY A5).transpose * walshY A5) 1 1 = ((walshY A2).transpose * walshY A2) 1 1 := by
    dsimp only [A5]; split_ifs
    · rw [← hC4]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.coe_one,
        walshY_submatrix_fcV1_id, Fin.sum_univ_three]
      norm_num [Fin.ext_iff]
    · exact hC4
  have h5_sgn : 43 / 100 ≤ walshY A5 0 0 ∧ walshY A5 0 2 ≤ -(43 / 100) ∧
      43 / 100 ≤ walshY A5 2 0 ∧ 43 / 100 ≤ walshY A5 2 2 := by
    have hfin : ∀ (u0 u1 v0 v1 : ℝ), 43 / 100 ≤ u0 → u1 ≤ -(43 / 100) →
        43 / 100 ≤ v0 → 43 / 100 ≤ |v1| →
        |u0 * v0 + u1 * v1| ≤ 1 / 89 + 9 / 4000 → 43 / 100 ≤ v1 := by
      intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 hdot
      rcases le_or_gt 0 v1 with hv1p | hv1n
      · rwa [abs_of_nonneg hv1p] at hv1
      · have hv1_neg : v1 ≤ -(43 / 100) := by linarith only [abs_of_neg hv1n, hv1]
        have hpos : 2 * (43 / 100 : ℝ) ^ 2 ≤ u0 * v0 + u1 * v1 := by
          nlinarith only [hu0, hu1, hv0, hv1_neg]
        have hle := (abs_le.mp hdot).2
        linarith only [hpos, hle]
    dsimp only [A5]
    split_ifs with hvneg
    · simp only [Equiv.Perm.coe_one, walshY_submatrix_fcV1_id, ↓reduceIte,
        if_neg (by decide : (2 : Fin 3) ≠ 0), one_mul, neg_mul]
      have hv0' : 43 / 100 ≤ -walshY A4 2 0 := by
        have := abs_of_neg hvneg; linarith only [this, hu_sgn.2.2.1]
      have hdot' : |walshY A4 0 0 * (-walshY A4 2 0) + walshY A4 0 2 * (-walshY A4 2 2)| ≤ 1 / 89 + 9 / 4000 := by
        have hid : walshY A4 0 0 * (-walshY A4 2 0) + walshY A4 0 2 * (-walshY A4 2 2) =
            -(walshY A4 0 0 * walshY A4 2 0 + walshY A4 0 2 * walshY A4 2 2) := by ring
        rw [hid, abs_neg]; exact hu_sgn.2.2.2.2
      exact ⟨hu_sgn.1, hu_sgn.2.1, hv0',
        hfin _ _ _ _ hu_sgn.1 hu_sgn.2.1 hv0' (by simpa [abs_neg] using hu_sgn.2.2.2.1) hdot'⟩
    · push Not at hvneg
      have hv0_pos : 0 < walshY A4 2 0 := by
        by_contra h0; push Not at h0
        have : walshY A4 2 0 = 0 := le_antisymm h0 hvneg
        have : |walshY A4 2 0| = 0 := by rw [this, abs_zero]
        linarith only [this, hu_sgn.2.2.1]
      have hv0' : 43 / 100 ≤ walshY A4 2 0 := by
        have := abs_of_pos hv0_pos; linarith only [this, hu_sgn.2.2.1]
      exact ⟨hu_sgn.1, hu_sgn.2.1, hv0',
        hfin _ _ _ _ hu_sgn.1 hu_sgn.2.1 hv0' hu_sgn.2.2.2.1 hu_sgn.2.2.2.2⟩
  have hpass2 := fourCycle_ball_pass2 hA5
    (by rw [hZ5_diag]; exact ha2_lo) (by rw [hZ5_diag]; exact ha2_hi)
    (by rw [hZ5_diag]; exact hc2_lo) (by rw [hZ5_diag]; exact hc2_hi)
    (by rw [hZ5_diag]; exact hb2_hi) (by rw [hC5]; exact hC2_2)
    (by rw [hK5]; exact hK2_hi) (by rw [hB5]; exact hneg)
    h5_sgn.1 h5_sgn.2.1 h5_sgn.2.2.1 h5_sgn.2.2.2
  have hL6 := fourCycle_taylor_pos hA5 hpass2.1 hpass2.2
  rw [hB5] at hL6
  have hmid_eq : IsFourCycleMidpoint A5 ↔ IsFourCycleMidpoint A := by
    have h54 : IsFourCycleMidpoint A5 ↔ IsFourCycleMidpoint A4 := by
      dsimp only [A5]; split_ifs
      · exact isFourCycleMidpoint_submatrix_iff A4 fcV1 (1 : Equiv.Perm (Fin 4))
      · rfl
    have h43 : IsFourCycleMidpoint A4 ↔ IsFourCycleMidpoint A3 := by
      dsimp only [A4]; split_ifs
      · exact isFourCycleMidpoint_submatrix_iff A3 fcV3 (1 : Equiv.Perm (Fin 4))
      · rfl
    have h32 : IsFourCycleMidpoint A3 ↔ IsFourCycleMidpoint A2 := by
      dsimp only [A3]; split_ifs
      · exact isFourCycleMidpoint_submatrix_iff A2 (1 : Equiv.Perm (Fin 4)) fcV1
      · rfl
    have h21' : IsFourCycleMidpoint A2 ↔ IsFourCycleMidpoint A1 :=
      isFourCycleMidpoint_submatrix_iff A1 σ12 σ12
    have h10' : IsFourCycleMidpoint A1 ↔ IsFourCycleMidpoint A :=
      isFourCycleMidpoint_submatrix_iff A (1 : Equiv.Perm (Fin 4)) (liftPerm3 τ)
    exact h54.trans (h43.trans (h32.trans (h21'.trans h10')))
  refine ⟨hL6.1, ⟨fun h0 => ?_, fun hM => ?_⟩⟩
  · have hstd : A5 = stdFourCycleMidpoint := hL6.2.mp h0
    exact hmid_eq.mp (hstd ▸ isFourCycleMidpoint_std)
  · exact (bernA2_eq_zero_of_fourCycleMidpoint hM).1

/-- Corollary of Lemma L7 for `Order4Complete.lean` and `Main.lean`: on the `ε = 1/4000`
4-cycle neighborhood, `0 < mincP8Deriv A θ` for all `θ ∈ (0, 1)`. -/
theorem fourCycle_ball_deriv_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (h21 : walshZ A 2 2 ≤ walshZ A 1 1) (h10 : walshZ A 1 1 ≤ walshZ A 0 0)
    (hb_lo : 1 / 2 - 1 / 4000 ≤ walshZ A 1 1) (ha_hi : walshZ A 0 0 ≤ 1 / 2 + 1 / 4000)
    (hc_hi : walshZ A 2 2 ≤ 1 / 4000) (hK_hi : walshK A ≤ 1 / 4000)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < mincP8Deriv A θ := by
  have hbern := (fourCycle_ball_bernA2_pos hA h21 h10 hb_lo ha_hi hc_hi hK_hi).1
  have hne : A ≠ J_mat 4 := by
    intro hJ
    have hz2_nn : 0 ≤ walshZ A 2 2 := by
      simp only [walshZ, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hs_pos : 0 < walshS A := by
      rw [walshS_eq_trace_Z]; linarith
    have hs_zero : walshS A = 0 := by
      rw [walshS_eq_frobNormSq_sub A hA, hJ, sub_self, frobNormSq]
      simp
    linarith
  exact mincP8Deriv_pos_of_bernA2_nonneg hA hne hbern hθ0 hθ1

end MincProblem8
