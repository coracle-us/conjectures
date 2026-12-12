import Conjectures.MincProblem8.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Minc Problem 8 at Order `n = 4`: Walsh–Hadamard & Bernstein Engine (Lemmas L1–L4)

This module formalizes Lemmas L1–L4:
- **Lemma L1 (`mincP8Poly_eq_walsh`, `mincP8Deriv_eq_bernstein`, `sigma2_walsh`, `sigma3_walsh`):**
  Exact polynomial identities in Walsh–Hadamard coordinates `Y = walshY A`, giving the degree-`2`
  Bernstein representation
  `mincP8Deriv A θ = θ * (bernA0 A * (1 - θ)^2 + 2 * bernA1 A * θ * (1 - θ) + bernA2 A * θ^2)`.
- **Lemma L2 (`bernA0_nonneg`, `bernA1_ge`, `mincP8Deriv_pos_of_bernA2_nonneg`):**
  Global nonnegativity `bernA0 A = s / 8 ≥ 0` and `bernA1 A ≥ (s^2 + s) / 16 + K / 8 ≥ 0`,
  strictly positive for `A ≠ J_mat 4`.
- **Lemma L3 (`qStar` bounds, `Qrow_le_sum_qStar`, `Qcol_le_sum_qStar`, `Qorth_sos_identity`):**
  Sharp piecewise envelope `q*(R)` and the exact orthogonal projection SOS identity for `Qmat Y`.
- **Lemma L4 (`g3`, `m3`, `sum_cube_ge_m3`, `bernA2_ge_row_m3`, `bernA2_ge_H3`):**
  Exact row-simplex cubic minimum `m_3(r) = r^2 + g_3(r)` and global lower bounds on `bernA2 A`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace MincProblem8

open GyiresConjecture20
open GyiresConjecture20.Order4

/-! ## Section 1: Lemma L1 — Walsh–Hadamard Coordinates & Bernstein Polynomials -/

lemma walshS_eq_frobNormSq_sub (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDoublyStochastic A) :
    walshS A = frobNormSq (A - J_mat 4) :=
  (frobNormSq_sub_J4_eq_walsh hA).symm

lemma walshZ_symm (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    walshZ A i j = walshZ A j i := by
  simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

lemma walshS_eq_trace_Z (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshS A = walshZ A 0 0 + walshZ A 1 1 + walshZ A 2 2 := by
  simp [walshS, walshZ, frobNormSq, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, sq]

lemma walshU_eq_D_add_K (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshU A = walshD A + walshK A := by
  have h10 : walshZ A 1 0 = walshZ A 0 1 := walshZ_symm A 1 0
  have h20 : walshZ A 2 0 = walshZ A 0 2 := walshZ_symm A 2 0
  have h21 : walshZ A 2 1 = walshZ A 1 2 := walshZ_symm A 2 1
  simp only [walshU, walshD, walshK, frobNormSq, Fin.sum_univ_three, h10, h20, h21]
  ring

lemma walshS_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ walshS A :=
  frobNormSq_nonneg _

lemma walshK_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ walshK A := by
  unfold walshK; positivity

lemma walshS_eq_zero_iff {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    walshS A = 0 ↔ A = J_mat 4 := by
  rw [walshS_eq_frobNormSq_sub A hA, frobNormSq_sub_J_mat_eq_zero_iff]

lemma blockDiag1_smul (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    H4 * blockDiag1 (θ • X) * H4 = (1 - θ) • J_mat 4 + θ • (H4 * blockDiag1 X * H4) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_mat_apply,
    H4_blockDiag1_apply]
  have hE : walshE (θ • X) i j = θ * walshE X i j := by
    simp only [walshE, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hE]
  norm_num
  ring

lemma poly_mat_eq_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (θ : ℝ) :
    (1 - θ) • J_mat 4 + θ • A = H4 * blockDiag1 (θ • walshY A) * H4 := by
  rw [blockDiag1_smul]
  have hAeq : H4 * blockDiag1 (walshY A) * H4 = A := (A_eq_H4_blockDiag1 hA).symm
  rw [hAeq]

lemma perm3_smul (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (θ • X).permanent = θ ^ 3 * X.permanent := by
  simp only [permanent_fin3, Matrix.smul_apply, smul_eq_mul]
  ring

lemma frobNormSq_smul_three (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq (θ • X) = θ ^ 2 * frobNormSq X := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

lemma frobNormSq_smul_mul_transpose (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq ((θ • X) * (θ • X)ᵀ) = θ ^ 4 * frobNormSq (X * Xᵀ) := by
  simp only [frobNormSq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_three]
  ring

lemma Qmat_smul (θ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat (θ • X) = θ ^ 4 * Qmat X := by
  simp only [Qmat, Qrow, Qcol, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- **Lemma L1(a):** Exact degree-`4` Taylor expansion of `mincP8Poly A θ` in Walsh coordinates. -/
theorem mincP8Poly_eq_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (θ : ℝ) :
    mincP8Poly A θ =
      3 / 32 + (walshS A / 16) * θ ^ 2 + ((walshY A).permanent / 4) * θ ^ 3 +
        ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * θ ^ 4 := by
  unfold mincP8Poly
  rw [poly_mat_eq_walsh hA θ, perm_H4_blockDiag1]
  rw [frobNormSq_smul_three, perm3_smul, frobNormSq_smul_mul_transpose, Qmat_smul]
  change 3 / 32 + 1 / 16 * (θ ^ 2 * walshS A) + 1 / 4 * (θ ^ 3 * (walshY A).permanent) +
      1 / 32 * (θ ^ 2 * walshS A) ^ 2 + 1 / 16 * (θ ^ 4 * walshU A) -
      3 / 8 * (θ ^ 4 * Qmat (walshY A)) = _
  ring

private def sumPairs4 (f : Fin 4 → Fin 4 → ℝ) : ℝ :=
  f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

private lemma sum_lt_eq_sumPairs4 (f : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i j else 0) = sumPairs4 f := by
  simp only [Fin.sum_univ_four, sumPairs4]
  norm_num [Fin.lt_def]
  ring

private lemma sigma2_eq_sumPairs4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    sigma2 M = sumPairs4 (fun r0 r1 =>
      sumPairs4 (fun c0 c1 => M r0 c0 * M r1 c1 + M r0 c1 * M r1 c0)) := by
  unfold sigma2
  have hin : ∀ r0 r1 : Fin 4,
      (if r0 < r1 then ∑ c0 : Fin 4, ∑ c1 : Fin 4, if c0 < c1 then
        M r0 c0 * M r1 c1 + M r0 c1 * M r1 c0 else 0 else 0) =
      (if r0 < r1 then sumPairs4 (fun c0 c1 => M r0 c0 * M r1 c1 + M r0 c1 * M r1 c0) else 0) := by
    intro r0 r1
    split_ifs
    · exact sum_lt_eq_sumPairs4 _
    · rfl
  simp_rw [hin]
  exact sum_lt_eq_sumPairs4 _

/-- **Lemma L1(b):** `sigma2 (J_4 + E) = 9 / 2 + frobNormSq E / 2` for any zero-row/col-sum `E`. -/
lemma sigma2_add_J4_of_zero_sum {E : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, E i j = 0)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, E i j = 0) :
    sigma2 (J_mat 4 + E) = 9 / 2 + frobNormSq E / 2 := by
  have hsum_all : ∑ i : Fin 4, ∑ j : Fin 4, E i j = 0 := by
    simp_rw [hrow]; simp
  have hquad_sym : sumPairs4 (fun r0 r1 =>
      sumPairs4 (fun c0 c1 => E r0 c0 * E r1 c1 + E r0 c1 * E r1 c0)) = frobNormSq E / 2 := by
    have h1 : ∀ r0 r1 : Fin 4,
        sumPairs4 (fun c0 c1 => E r0 c0 * E r1 c1 + E r0 c1 * E r1 c0) =
        ((∑ c0 : Fin 4, E r0 c0) * (∑ c1 : Fin 4, E r1 c1) - ∑ c : Fin 4, E r0 c * E r1 c) := by
      intro r0 r1
      simp only [sumPairs4, Fin.sum_univ_four]
      ring
    have h2 : ∀ r0 r1 : Fin 4,
        sumPairs4 (fun c0 c1 => E r0 c0 * E r1 c1 + E r0 c1 * E r1 c0) =
        -∑ c : Fin 4, E r0 c * E r1 c := by
      intro r0 r1
      rw [h1 r0 r1, hrow r0, zero_mul, zero_sub]
    simp_rw [h2]
    have hswap : 2 * sumPairs4 (fun r0 r1 => -∑ c : Fin 4, E r0 c * E r1 c) =
        -(∑ c : Fin 4, (∑ r0 : Fin 4, E r0 c) * (∑ r1 : Fin 4, E r1 c) -
          ∑ c : Fin 4, ∑ r : Fin 4, (E r c) ^ 2) := by
      simp only [sumPairs4, Fin.sum_univ_four]
      ring
    have hcol0 : ∑ c : Fin 4, (∑ r0 : Fin 4, E r0 c) * (∑ r1 : Fin 4, E r1 c) = 0 := by
      simp_rw [hcol, zero_mul, Finset.sum_const_zero]
    have hfrob : ∑ c : Fin 4, ∑ r : Fin 4, (E r c) ^ 2 = frobNormSq E := by
      rw [Finset.sum_comm]; rfl
    rw [hcol0, hfrob, zero_sub, neg_neg] at hswap
    linarith
  have hlin : sumPairs4 (fun r0 r1 =>
      sumPairs4 (fun c0 c1 => E r0 c0 + E r1 c1 + E r0 c1 + E r1 c0)) = 0 := by
    have h9 : sumPairs4 (fun r0 r1 =>
        sumPairs4 (fun c0 c1 => E r0 c0 + E r1 c1 + E r0 c1 + E r1 c0)) =
        9 * ∑ i : Fin 4, ∑ j : Fin 4, E i j := by
      simp only [sumPairs4, Fin.sum_univ_four]
      ring
    rw [h9, hsum_all, mul_zero]
  rw [sigma2_eq_sumPairs4]
  have hexpand : sumPairs4 (fun r0 r1 => sumPairs4 (fun c0 c1 =>
      (J_mat 4 + E) r0 c0 * (J_mat 4 + E) r1 c1 + (J_mat 4 + E) r0 c1 * (J_mat 4 + E) r1 c0)) =
      9 / 2 + (1 / 4 : ℝ) * sumPairs4 (fun r0 r1 => sumPairs4 (fun c0 c1 =>
        E r0 c0 + E r1 c1 + E r0 c1 + E r1 c0)) +
      sumPairs4 (fun r0 r1 => sumPairs4 (fun c0 c1 =>
        E r0 c0 * E r1 c1 + E r0 c1 * E r1 c0)) := by
    simp only [sumPairs4, Matrix.add_apply, J_mat_apply]
    norm_num
    ring
  rw [hexpand, hlin, hquad_sym]
  ring

/-- `sigma2 A = 9 / 2 + walshS A / 2` for every `A ∈ Ω_4`. -/
lemma sigma2_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    sigma2 A = 9 / 2 + walshS A / 2 := by
  have hAeq : A = J_mat 4 + (A - J_mat 4) := by ext i j; simp
  have hr : ∀ i : Fin 4, ∑ j : Fin 4, (A - J_mat 4) i j = 0 :=
    hA.sub_J_mat_row_sum (by norm_num)
  have hc : ∀ j : Fin 4, ∑ i : Fin 4, (A - J_mat 4) i j = 0 :=
    hA.sub_J_mat_col_sum (by norm_num)
  conv_lhs => rw [hAeq]
  rw [sigma2_add_J4_of_zero_sum hr hc, walshS_eq_frobNormSq_sub A hA]

/-- `sigma3 A = 3 / 2 + walshS A / 2 + (walshY A).permanent` for every `A ∈ Ω_4`. -/
lemma sigma3_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    sigma3 A = 3 / 2 + walshS A / 2 + (walshY A).permanent := by
  have hpoly : mincP8Poly A = fun θ =>
      3 / 32 + (walshS A / 16) * θ ^ 2 + ((walshY A).permanent / 4) * θ ^ 3 +
        ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * θ ^ 4 := by
    ext θ; exact mincP8Poly_eq_walsh hA θ
  have hderiv1 : HasDerivAt (mincP8Poly A)
      (walshS A / 8 + 3 / 4 * (walshY A).permanent +
        4 * ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A))) 1 := by
    rw [hpoly]
    have h0 := hasDerivAt_const (1 : ℝ) (3 / 32 : ℝ)
    have h2 : HasDerivAt (fun θ : ℝ => (walshS A / 16) * θ ^ 2)
        ((walshS A / 16) * (2 * (1 : ℝ) ^ 1)) 1 :=
      (hasDerivAt_pow 2 (1 : ℝ)).const_mul (walshS A / 16)
    have h3 : HasDerivAt (fun θ : ℝ => ((walshY A).permanent / 4) * θ ^ 3)
        (((walshY A).permanent / 4) * (3 * (1 : ℝ) ^ 2)) 1 :=
      (hasDerivAt_pow 3 (1 : ℝ)).const_mul ((walshY A).permanent / 4)
    have h4 : HasDerivAt (fun θ : ℝ => ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * θ ^ 4)
        (((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * (4 * (1 : ℝ) ^ 3)) 1 :=
      (hasDerivAt_pow 4 (1 : ℝ)).const_mul ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A))
    have hsum := ((h0.add h2).add h3).add h4
    refine hsum.congr_deriv ?_
    ring
  have hEq : mincP8Deriv A 1 =
      walshS A / 8 + 3 / 4 * (walshY A).permanent +
        4 * ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) :=
    (hasDerivAt_mincP8Poly A 1).unique hderiv1
  rw [mincP8Deriv_at_one, bernA2] at hEq
  have hperA : A.permanent =
      3 / 32 + walshS A / 16 + (walshY A).permanent / 4 +
        ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) := by
    have h1 := mincP8Poly_eq_walsh hA 1
    rw [mincP8Poly_one] at h1
    linarith [h1]
  linarith

/-- `bernA0 A = walshS A / 8` for `A ∈ Ω_4`. -/
lemma bernA0_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    bernA0 A = walshS A / 8 := by
  unfold bernA0
  rw [sigma2_walsh hA]
  ring

/-- `bernA1 A = walshS A / 8 + 3 / 8 * (walshY A).permanent` for `A ∈ Ω_4`. -/
lemma bernA1_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    bernA1 A = walshS A / 8 + 3 / 8 * (walshY A).permanent := by
  unfold bernA1
  rw [sigma2_walsh hA, sigma3_walsh hA]
  ring

/-- `bernA2 A = walshS A / 8 + 3/4 * per(Y) + s^2/8 + u/4 - 3/2 * Q(Y)` for `A ∈ Ω_4`. -/
lemma bernA2_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    bernA2 A =
      walshS A / 8 + 3 / 4 * (walshY A).permanent +
        (walshS A) ^ 2 / 8 + walshU A / 4 - 3 / 2 * Qmat (walshY A) := by
  unfold bernA2
  have hperA : A.permanent =
      3 / 32 + walshS A / 16 + (walshY A).permanent / 4 +
        ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) := by
    have h1 := mincP8Poly_eq_walsh hA 1
    rw [mincP8Poly_one] at h1
    linarith [h1]
  rw [hperA, sigma3_walsh hA]
  ring

/-- **Lemma L1(c):** Exact degree-`2` Bernstein representation of `mincP8Deriv A θ / θ`. -/
theorem mincP8Deriv_eq_bernstein {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (θ : ℝ) :
    mincP8Deriv A θ =
      θ * (bernA0 A * (1 - θ) ^ 2 + 2 * bernA1 A * θ * (1 - θ) + bernA2 A * θ ^ 2) := by
  have hpoly : mincP8Poly A = fun t =>
      3 / 32 + (walshS A / 16) * t ^ 2 + ((walshY A).permanent / 4) * t ^ 3 +
        ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * t ^ 4 := by
    ext t; exact mincP8Poly_eq_walsh hA t
  have hderiv : HasDerivAt (mincP8Poly A)
      (2 * (walshS A / 16) * θ + 3 * ((walshY A).permanent / 4) * θ ^ 2 +
        4 * ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * θ ^ 3) θ := by
    rw [hpoly]
    have h0 := hasDerivAt_const θ (3 / 32 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (walshS A / 16) * t ^ 2)
        ((walshS A / 16) * (2 * θ ^ 1)) θ :=
      (hasDerivAt_pow 2 θ).const_mul (walshS A / 16)
    have h3 : HasDerivAt (fun t : ℝ => ((walshY A).permanent / 4) * t ^ 3)
        (((walshY A).permanent / 4) * (3 * θ ^ 2)) θ :=
      (hasDerivAt_pow 3 θ).const_mul ((walshY A).permanent / 4)
    have h4 : HasDerivAt (fun t : ℝ => ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * t ^ 4)
        (((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A)) * (4 * θ ^ 3)) θ :=
      (hasDerivAt_pow 4 θ).const_mul ((walshS A) ^ 2 / 32 + walshU A / 16 - 3 / 8 * Qmat (walshY A))
    have hsum := ((h0.add h2).add h3).add h4
    refine hsum.congr_deriv ?_
    ring
  have hEq := (hasDerivAt_mincP8Poly A θ).unique hderiv
  rw [hEq, bernA0_eq hA, bernA1_eq hA, bernA2_eq hA]
  ring

/-! ## Section 2: Lemma L2 — Exact Global Positivity of `A_0` and `A_1` -/

lemma sum_Aij_cubed_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 =
      1 / 4 + 3 / 4 * walshS A + ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 3 := by
  have hE : ∀ i j : Fin 4, A i j = 1 / 4 + (A - J_mat 4) i j := fun i j => by
    simp [J_mat_apply]
  have hsumE : ∑ i : Fin 4, ∑ j : Fin 4, (A - J_mat 4) i j = 0 := by
    simp_rw [hA.sub_J_mat_row_sum (by norm_num)]; simp
  have hE2 : ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 2 = walshS A :=
    (walshS_eq_frobNormSq_sub A hA).symm
  have hexp : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 64 : ℝ) + (3 / 16 : ℝ) * (A - J_mat 4) i j +
          (3 / 4 : ℝ) * ((A - J_mat 4) i j) ^ 2 + ((A - J_mat 4) i j) ^ 3) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hE i j]; ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsumE, hE2]
  ring

lemma bernA1_eq_sum_cubes {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    bernA1 A = (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 - (1 + walshS A) / 16 := by
  have hperY : (1 / 4 : ℝ) * (walshY A).permanent =
      (1 / 6 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 3 := by
    have h := perm3_eq_sum_cubes (walshY A)
    have hsub : H4 * blockDiag0 (walshY A) * H4 = A - J_mat 4 :=
      (A_sub_J4_eq_H4_blockDiag0 hA).symm
    rwa [hsub] at h
  rw [bernA1_eq hA, sum_Aij_cubed_eq hA]
  linarith

lemma row_sq_sum_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) ^ 2 =
      (1 + walshS A) ^ 2 / 4 + walshK A / 2 := by
  have h := sum_row_sq_sq_eq (walshY A)
  dsimp only at h
  have hAeq : H4 * blockDiag1 (walshY A) * H4 = A := (A_eq_H4_blockDiag1 hA).symm
  rw [hAeq] at h
  change _ = (1 + walshS A) ^ 2 / 4 + walshK A / 2
  rw [h]
  unfold walshS walshK walshZ
  ring

lemma row_cube_ge_sq_sq {x : Fin 4 → ℝ} (hx : ∀ j, 0 ≤ x j) (hsum : ∑ j : Fin 4, x j = 1) :
    (∑ j : Fin 4, (x j) ^ 2) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 3 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun j => Real.sqrt (x j)) (fun j => Real.sqrt (x j) * x j)
  have hL : (∑ j : Fin 4, Real.sqrt (x j) * (Real.sqrt (x j) * x j)) = ∑ j : Fin 4, (x j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hx j), sq]
  have hR1 : (∑ j : Fin 4, (Real.sqrt (x j)) ^ 2) = 1 := by
    have : (∑ j : Fin 4, (Real.sqrt (x j)) ^ 2) = ∑ j : Fin 4, x j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hx j)
    rw [this, hsum]
  have hR2 : (∑ j : Fin 4, (Real.sqrt (x j) * x j) ^ 2) = ∑ j : Fin 4, (x j) ^ 3 :=
    Finset.sum_congr rfl fun j _ => by
      rw [mul_pow, Real.sq_sqrt (hx j)]
      ring
  rw [hL, hR1, hR2, one_mul] at hcs
  exact hcs

/-- **Lemma L2:** Global lower bound `bernA1 A ≥ (s^2 + s) / 16 + K / 8 ≥ 0`. -/
theorem bernA1_ge {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ((walshS A) ^ 2 + walshS A) / 16 + walshK A / 8 ≤ bernA1 A := by
  have hrow : ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) ^ 2 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 :=
    Finset.sum_le_sum fun i _ => row_cube_ge_sq_sq (fun j => hA.nonneg i j) (hA.row_sum i)
  rw [row_sq_sum_eq hA] at hrow
  rw [bernA1_eq_sum_cubes hA]
  linarith

lemma bernA0_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    0 ≤ bernA0 A := by
  rw [bernA0_eq hA]
  exact div_nonneg (walshS_nonneg A) (by norm_num)

lemma bernA1_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    0 ≤ bernA1 A := by
  have h := bernA1_ge hA
  have hs := walshS_nonneg A
  have hK := walshK_nonneg A
  nlinarith

lemma bernA0_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hne : A ≠ J_mat 4) : 0 < bernA0 A := by
  rw [bernA0_eq hA]
  have hs0 : walshS A ≠ 0 := fun h => hne ((walshS_eq_zero_iff hA).mp h)
  have hs : 0 < walshS A := lt_of_le_of_ne (walshS_nonneg A) (Ne.symm hs0)
  linarith

lemma bernA1_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hne : A ≠ J_mat 4) : 0 < bernA1 A := by
  have hs0 : walshS A ≠ 0 := fun h => hne ((walshS_eq_zero_iff hA).mp h)
  have hs : 0 < walshS A := lt_of_le_of_ne (walshS_nonneg A) (Ne.symm hs0)
  have hK := walshK_nonneg A
  have h := bernA1_ge hA
  nlinarith

/-- Whenever `A ∈ Ω_4 \ {J_4}` and `0 ≤ bernA2 A`, the derivative `mincP8Deriv A θ` is
strictly positive on `(0, 1)`. -/
theorem mincP8Deriv_pos_of_bernA2_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (hne : A ≠ J_mat 4) (hA2 : 0 ≤ bernA2 A)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < mincP8Deriv A θ := by
  rw [mincP8Deriv_eq_bernstein hA θ]
  have h0 : 0 < bernA0 A := bernA0_pos hA hne
  have h1 : 0 < bernA1 A := bernA1_pos hA hne
  have h1t : 0 < 1 - θ := sub_pos.mpr hθ1
  have ht0 : 0 < bernA0 A * (1 - θ) ^ 2 := by positivity
  have ht1 : 0 ≤ 2 * bernA1 A * θ * (1 - θ) := by positivity
  have ht2 : 0 ≤ bernA2 A * θ ^ 2 := by positivity
  have hsum : 0 < bernA0 A * (1 - θ) ^ 2 + 2 * bernA1 A * θ * (1 - θ) + bernA2 A * θ ^ 2 := by
    linarith
  exact mul_pos hθ0 hsum

/-! ## Section 3: Lemma L3 — Sharp `q*(R)` Envelope & `Q_orth` SOS Identity -/

lemma qStar_nonneg (x : ℝ) : 0 ≤ qStar x := by
  unfold qStar
  split_ifs with h13 h12
  · positivity
  · have ht : 0 ≤ Real.sqrt (6 * x - 2) := Real.sqrt_nonneg _
    positivity
  · positivity

lemma qStar_le_eighth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qStar x ≤ x / 8 := by
  unfold qStar
  split_ifs with h13 h12
  · nlinarith
  · set t := Real.sqrt (6 * x - 2)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 6 * x - 2 := Real.sq_sqrt (by linarith)
    have hx : x = (t ^ 2 + 2) / 6 := by linarith
    have ht_le : t ≤ 1 := by nlinarith
    have hid : x / 8 - (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 =
        (1 - t) * (2 + 2 * t + 11 * t ^ 2 + 3 * t ^ 3) / 432 := by rw [hx]; ring
    have hnn : 0 ≤ (1 - t) * (2 + 2 * t + 11 * t ^ 2 + 3 * t ^ 3) / 432 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith
  · have hid : x / 8 - (1 - x) ^ 2 / 4 = (2 * x - 1) * (2 - x) / 8 := by ring
    have hnn : 0 ≤ (2 * x - 1) * (2 - x) / 8 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith

lemma qStar_le_tent {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qStar x ≤ 1 / 16 - |x - 1 / 2| / 8 := by
  rcases le_or_gt x (1 / 2) with hx12 | hx12
  · rw [abs_of_nonpos (by linarith)]
    have h8 := qStar_le_eighth hx0 hx1
    linarith
  · unfold qStar
    rw [if_neg (by linarith), if_neg (by linarith), abs_of_nonneg (by linarith)]
    have hid : (1 / 16 - (x - 1 / 2) / 8) - (1 - x) ^ 2 / 4 =
        (x - 1 / 2) * (1 - x) / 4 := by ring
    have hnn : 0 ≤ (x - 1 / 2) * (1 - x) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith

lemma Qrow_le_sum_qStar {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    Qrow (walshY A) ≤ ∑ i : Fin 3, qStar (walshZ A i i) := by
  unfold Qrow
  refine Finset.sum_le_sum fun i _ => ?_
  have hZi : walshZ A i i =
      |walshY A i 0| ^ 2 + |walshY A i 1| ^ 2 + |walshY A i 2| ^ 2 := by
    simp [walshZ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hq := quartic_3vec_le_qStar (abs_nonneg (walshY A i 0))
    (abs_nonneg (walshY A i 1)) (abs_nonneg (walshY A i 2)) (walsh_l1_row hA i)
  simpa only [sq_abs, hZi] using hq

lemma Qcol_le_sum_qStar {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    Qcol (walshY A) ≤ ∑ j : Fin 3, qStar (((walshY A)ᵀ * walshY A) j j) := by
  unfold Qcol
  refine Finset.sum_le_sum fun j _ => ?_
  have hCj : ((walshY A)ᵀ * walshY A) j j =
      |walshY A 0 j| ^ 2 + |walshY A 1 j| ^ 2 + |walshY A 2 j| ^ 2 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hq := quartic_3vec_le_qStar (abs_nonneg (walshY A 0 j))
    (abs_nonneg (walshY A 1 j)) (abs_nonneg (walshY A 2 j)) (walsh_l1_col hA j)
  simpa only [sq_abs, hCj] using hq

lemma Qcol_le_eighth_s {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    Qcol (walshY A) ≤ walshS A / 8 := by
  have h1 := Qcol_le_sum_qStar hA
  have hC_bounds : ∀ j : Fin 3,
      0 ≤ ((walshY A)ᵀ * walshY A) j j ∧ ((walshY A)ᵀ * walshY A) j j ≤ 1 := by
    intro j
    have hCj : ((walshY A)ᵀ * walshY A) j j =
        |walshY A 0 j| ^ 2 + |walshY A 1 j| ^ 2 + |walshY A 2 j| ^ 2 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
    rw [hCj]
    have hl1 : |walshY A 0 j| + |walshY A 1 j| + |walshY A 2 j| ≤ 1 := walsh_l1_col hA j
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (walshY A 0 j), abs_nonneg (walshY A 1 j), abs_nonneg (walshY A 2 j)]
  have h2 : ∑ j : Fin 3, qStar (((walshY A)ᵀ * walshY A) j j) ≤
      ∑ j : Fin 3, ((walshY A)ᵀ * walshY A) j j / 8 :=
    Finset.sum_le_sum fun j _ => qStar_le_eighth (hC_bounds j).1 (hC_bounds j).2
  have hS : ∑ j : Fin 3, ((walshY A)ᵀ * walshY A) j j = walshS A := by
    simp [walshS, frobNormSq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
    ring
  rw [← Finset.sum_div, hS] at h2
  exact h1.trans h2

/-- Fourth-power entry sum `S_4(Y) = ∑_{i,j} Y_{ij}^4`. -/
def walshS4 (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (Y i j) ^ 4

/-- Column-diagonal Gram sum `D_col(Y) = ∑_j ((Yᵀ Y)_{jj})^2`. -/
def walshDcol (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ j : Fin 3, ((Yᵀ * Y) j j) ^ 2

/-- Row-diagonal Gram sum `D_row(Y) = ∑_i ((Y Yᵀ)_{ii})^2`. -/
def walshDrow (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ((Y * Yᵀ) i i) ^ 2

/-- Exact identity `Qmat Y = (D_row + D_col) / 2 - S_4`. -/
lemma Qmat_eq_half_D_sub_S4 (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat Y = (walshDrow Y + walshDcol Y) / 2 - walshS4 Y := by
  simp only [Qmat, Qrow, Qcol, walshDrow, walshDcol, walshS4,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- **Exact `Q_orth` SOS Identity:**
`Qmat Y = (D_row + D_col) / 6 + s^2 / 9 - ∑_{i,j} (Y_{ij}^2 - R_i/3 - C_j/3 + s/9)^2`. -/
theorem Qorth_sos_identity (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    let s := frobNormSq Y
    let R := fun i : Fin 3 => (Y * Yᵀ) i i
    let C := fun j : Fin 3 => (Yᵀ * Y) j j
    Qmat Y = (walshDrow Y + walshDcol Y) / 6 + s ^ 2 / 9 -
      ∑ i : Fin 3, ∑ j : Fin 3, ((Y i j) ^ 2 - R i / 3 - C j / 3 + s / 9) ^ 2 := by
  intro s R C
  rw [Qmat_eq_half_D_sub_S4 Y]
  have hsos : ∑ i : Fin 3, ∑ j : Fin 3, ((Y i j) ^ 2 - R i / 3 - C j / 3 + s / 9) ^ 2 =
      walshS4 Y - walshDrow Y / 3 - walshDcol Y / 3 + s ^ 2 / 9 := by
    simp only [s, R, C, frobNormSq, walshS4, walshDrow, walshDcol,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [hsos]
  ring

lemma Qmat_le_orth (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat Y ≤ (walshDrow Y + walshDcol Y) / 6 + (frobNormSq Y) ^ 2 / 9 := by
  have h := Qorth_sos_identity Y
  dsimp only at h
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      ((Y i j) ^ 2 - (Y * Yᵀ) i i / 3 - (Yᵀ * Y) j j / 3 + frobNormSq Y / 9) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma walshDcol_le_u (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    walshDcol Y ≤ frobNormSq (Y * Yᵀ) := by
  rw [← frobNormSq_mul_transpose_comm Y]
  simp only [walshDcol, frobNormSq, Fin.sum_univ_three]
  linarith [sq_nonneg ((Yᵀ * Y) 0 1), sq_nonneg ((Yᵀ * Y) 0 2),
    sq_nonneg ((Yᵀ * Y) 1 0), sq_nonneg ((Yᵀ * Y) 1 2),
    sq_nonneg ((Yᵀ * Y) 2 0), sq_nonneg ((Yᵀ * Y) 2 1)]

/-- `u / 4 - 3 / 2 * Qmat Y ≥ - D_row / 4 - s^2 / 6`. -/
lemma orth_quartic_lower_bound (A : Matrix (Fin 4) (Fin 4) ℝ) :
    -(walshD A) / 4 - (walshS A) ^ 2 / 6 ≤ walshU A / 4 - 3 / 2 * Qmat (walshY A) := by
  have hQ := Qmat_le_orth (walshY A)
  have hDc := walshDcol_le_u (walshY A)
  have hDr : walshDrow (walshY A) = walshD A := by
    simp [walshDrow, walshD, walshZ, Fin.sum_univ_three]
  have hU : frobNormSq (walshY A * (walshY A)ᵀ) = walshU A := rfl
  have hS : frobNormSq (walshY A) = walshS A := rfl
  rw [hDr, hS] at hQ
  rw [hU] at hDc
  linarith

/-! ## Section 4: Lemma L4 — Exact Row-Simplex Cubic Minimum `m_3(r) = r^2 + g_3(r)` -/

/-- Excess cubic function `g_3(r) = m_3(r) - r^2 ≥ 0` on the `4`-simplex. -/
noncomputable def g3 (r : ℝ) : ℝ :=
  if r ≤ 1 / 4 then 0
  else if r ≤ 1 / 3 then
    let t := Real.sqrt (12 * r - 3)
    t ^ 2 * (1 - t) * (3 + t) / 144
  else if r ≤ 1 / 2 then
    let t := Real.sqrt (6 * r - 2)
    t ^ 2 * (1 - t) * (2 + t) / 36
  else if r ≤ 1 then
    (r - 1 / 2) * (1 - r)
  else 0

/-- Exact minimum of `∑_{j=0}^3 x_j^3` on `{x ≥ 0, ∑ x_j = 1, ∑ x_j^2 = r}`. -/
noncomputable def m3 (r : ℝ) : ℝ := r ^ 2 + g3 r

lemma g3_nonneg (r : ℝ) : 0 ≤ g3 r := by
  unfold g3
  split_ifs with h14 h13 h12 h1
  · rfl
  · set t := Real.sqrt (12 * r - 3)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 12 * r - 3 := Real.sq_sqrt (by linarith)
    have ht_le : t ≤ 1 := by nlinarith
    have h1t : 0 ≤ 1 - t := by linarith
    positivity
  · set t := Real.sqrt (6 * r - 2)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 6 * r - 2 := Real.sq_sqrt (by linarith)
    have ht_le : t ≤ 1 := by nlinarith
    have h1t : 0 ≤ 1 - t := by linarith
    positivity
  · exact mul_nonneg (by linarith) (by linarith)
  · rfl

lemma g3_ge_B1 {r : ℝ} (hr1 : 1 / 4 ≤ r) (hr2 : r ≤ 1 / 3) :
    (1 / 3 - r) * (r - 1 / 4) ≤ g3 r := by
  rcases eq_or_lt_of_le hr1 with rfl | hgt
  · unfold g3; rw [if_pos (le_refl _)]; norm_num
  · unfold g3
    rw [if_neg (by linarith), if_pos hr2]
    set t := Real.sqrt (12 * r - 3)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 12 * r - 3 := Real.sq_sqrt (by linarith)
    have hr_t : r = (t ^ 2 + 3) / 12 := by linarith
    have ht_le : t ≤ 1 := by nlinarith
    have hid : t ^ 2 * (1 - t) * (3 + t) / 144 - (1 / 3 - r) * (r - 1 / 4) =
        t ^ 2 * (1 - t) / 72 := by rw [hr_t]; ring
    have hnn : 0 ≤ t ^ 2 * (1 - t) / 72 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith

lemma g3_ge_B2 {r : ℝ} (_hr1 : 1 / 3 ≤ r) (hr2 : r ≤ 1 / 2) :
    (1 / 2) * (1 / 2 - r) * (r - 1 / 3) ≤ g3 r := by
  rcases eq_or_lt_of_le _hr1 with rfl | hgt
  · have h0 := g3_nonneg (1 / 3)
    linarith
  · unfold g3
    rw [if_neg (by linarith), if_neg (by linarith), if_pos hr2]
    set t := Real.sqrt (6 * r - 2)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 6 * r - 2 := Real.sq_sqrt (by linarith)
    have hr_t : r = (t ^ 2 + 2) / 6 := by linarith
    have ht_le : t ≤ 1 := by nlinarith
    have hid : t ^ 2 * (1 - t) * (2 + t) / 36 - (1 / 2) * (1 / 2 - r) * (r - 1 / 3) =
        t ^ 2 * (1 - t) * (3 + t) / 72 := by rw [hr_t]; ring
    have hnn : 0 ≤ t ^ 2 * (1 - t) * (3 + t) / 72 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith

lemma g3_eq_B3 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1) :
    g3 r = (r - 1 / 2) * (1 - r) := by
  rcases eq_or_lt_of_le hr1 with rfl | hgt
  · unfold g3; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (le_refl _)]
    have hsq : Real.sqrt (6 * (1 / 2 : ℝ) - 2) = 1 := by norm_num
    rw [hsq]; norm_num
  · unfold g3
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos hr2]

lemma g3_ge_B3_all {r : ℝ} (_hr1 : 1 / 4 ≤ r) (hr2 : r ≤ 1) :
    (r - 1 / 2) * (1 - r) ≤ g3 r := by
  rcases le_total r (1 / 2) with h12 | h12
  · have hle0 : (r - 1 / 2) * (1 - r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact hle0.trans (g3_nonneg r)
  · rw [g3_eq_B3 h12 hr2]

private lemma sum_cube_3_ge_half {u v w S R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hS : u + v + w = S) (hR : u ^ 2 + v ^ 2 + w ^ 2 = R) :
    S * (3 * R - S ^ 2) / 2 ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  have hid : u ^ 3 + v ^ 3 + w ^ 3 - S * (3 * R - S ^ 2) / 2 = 3 * u * v * w := by
    rw [← hS, ← hR]; ring
  have hnn : 0 ≤ 3 * u * v * w := by positivity
  linarith

private lemma sum_cube_3_sorted_ge_mid {u v w S R : ℝ}
    (huv : u ≤ v) (hvw : v ≤ w) (hSpos : 0 < S)
    (hS : u + v + w = S) (hR : u ^ 2 + v ^ 2 + w ^ 2 = R)
    (hR_lo : S ^ 2 / 3 ≤ R) (hR_hi : R ≤ S ^ 2 / 2) :
    let σ := Real.sqrt (6 * R - 2 * S ^ 2)
    S * R - 2 / 9 * S ^ 3 - σ ^ 3 / 36 ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  intro σ
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = 6 * R - 2 * S ^ 2 := Real.sq_sqrt (by linarith)
  have hR_σ : 6 * R = 2 * S ^ 2 + σ ^ 2 := by linarith
  have hσ_le_S : σ ≤ S := by nlinarith
  set w1 := (2 * S + σ) / 6
  set w0 := (2 * S - σ) / 6
  have hw0_le_w1 : w0 ≤ w1 := by dsimp only [w0, w1]; linarith
  set e2 := u * v + u * w + v * w
  have he2 : e2 = (S ^ 2 - R) / 2 := by dsimp only [e2]; rw [← hS, ← hR]; ring
  have he2_σ : e2 = (4 * S ^ 2 - σ ^ 2) / 12 := by rw [he2]; linarith
  have hquad : ∀ z : ℝ, 3 * z ^ 2 - 2 * S * z + e2 = 3 * (z - w0) * (z - w1) := fun z => by
    rw [he2_σ]; dsimp only [w0, w1]; ring
  have hv_le : (v - w0) * (v - w1) ≤ 0 := by
    have h1 : 3 * v ^ 2 - 2 * S * v + e2 = (v - u) * (v - w) := by
      dsimp only [e2]; rw [← hS]; ring
    have h2 : (v - u) * (v - w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith [hquad v]
  have hw_ge : 0 ≤ (w - w0) * (w - w1) := by
    have h1 : 3 * w ^ 2 - 2 * S * w + e2 = (w - u) * (w - v) := by
      dsimp only [e2]; rw [← hS]; ring
    have h2 : 0 ≤ (w - u) * (w - v) := mul_nonneg (by linarith) (by linarith)
    linarith [hquad w]
  have hv_le_w1 : v ≤ w1 := by
    by_contra hgt; push Not at hgt
    have h1 : 0 < v - w1 := by linarith
    have h2 : 0 < v - w0 := by linarith
    linarith [mul_pos h2 h1]
  have hw1_le_w : w1 ≤ w := by
    by_contra hgt; push Not at hgt
    have h1 : w - w1 < 0 := by linarith
    have hw0_le_v : w0 ≤ v := by
      by_contra hlt; push Not at hlt
      have ha1 : v - w0 < 0 := by linarith
      have ha2 : v - w1 < 0 := by linarith
      linarith [mul_pos_of_neg_of_neg ha1 ha2]
    by_cases hww0 : w = w0
    · have hS_le3w : S ≤ 3 * w := by rw [← hS]; linarith
      have hw_diff : w1 - w0 = 2 * (S - 3 * w0) / 3 := by dsimp only [w0, w1]; ring
      linarith
    · have h2 : 0 < w - w0 := lt_of_le_of_ne (by linarith) (fun h => hww0 (by linarith))
      linarith [mul_neg_of_pos_of_neg h2 h1]
  have he3 : w1 ^ 3 - S * w1 ^ 2 + e2 * w1 ≤ u * v * w := by
    have hid : (w1 - u) * (w1 - v) * (w1 - w) = w1 ^ 3 - S * w1 ^ 2 + e2 * w1 - u * v * w := by
      dsimp only [e2]; rw [← hS]; ring
    have h1 : 0 ≤ (w1 - u) * (w1 - v) :=
      mul_nonneg (by linarith) (by linarith)
    have hle0 : (w1 - u) * (w1 - v) * (w1 - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    linarith
  have hsum_id : u ^ 3 + v ^ 3 + w ^ 3 = S * (3 * R - S ^ 2) / 2 + 3 * (u * v * w) := by
    rw [← hS, ← hR]; ring
  have hrhs_id : S * (3 * R - S ^ 2) / 2 + 3 * (w1 ^ 3 - S * w1 ^ 2 + e2 * w1) =
      S * R - 2 / 9 * S ^ 3 - σ ^ 3 / 36 := by
    have hR1 : R = (2 * S ^ 2 + σ ^ 2) / 6 := by linarith
    rw [he2_σ, hR1]
    dsimp only [w1]
    ring
  linarith

private lemma cubic_factor_distinct {b c d y0 y1 y2 : ℝ}
    (hy01 : y0 < y1) (hy12 : y1 < y2)
    (h0 : 4 * y0 ^ 3 + b * y0 ^ 2 + c * y0 + d = 0)
    (h1 : 4 * y1 ^ 3 + b * y1 ^ 2 + c * y1 + d = 0)
    (h2 : 4 * y2 ^ 3 + b * y2 ^ 2 + c * y2 + d = 0) :
    ∀ z : ℝ, 4 * z ^ 3 + b * z ^ 2 + c * z + d = 4 * (z - y0) * (z - y1) * (z - y2) := by
  have h10 : y1 - y0 ≠ 0 := by linarith
  have h20 : y2 - y0 ≠ 0 := by linarith
  have h21 : y2 - y1 ≠ 0 := by linarith
  have hd10 : 4 * (y1 ^ 2 + y1 * y0 + y0 ^ 2) + b * (y1 + y0) + c = 0 := by
    have hid : (4 * y1 ^ 3 + b * y1 ^ 2 + c * y1 + d) - (4 * y0 ^ 3 + b * y0 ^ 2 + c * y0 + d) =
        (y1 - y0) * (4 * (y1 ^ 2 + y1 * y0 + y0 ^ 2) + b * (y1 + y0) + c) := by ring
    rw [h1, h0, sub_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left h10
  have hd20 : 4 * (y2 ^ 2 + y2 * y0 + y0 ^ 2) + b * (y2 + y0) + c = 0 := by
    have hid : (4 * y2 ^ 3 + b * y2 ^ 2 + c * y2 + d) - (4 * y0 ^ 3 + b * y0 ^ 2 + c * y0 + d) =
        (y2 - y0) * (4 * (y2 ^ 2 + y2 * y0 + y0 ^ 2) + b * (y2 + y0) + c) := by ring
    rw [h2, h0, sub_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left h20
  have hb : b = -4 * (y0 + y1 + y2) := by
    have hid : (4 * (y2 ^ 2 + y2 * y0 + y0 ^ 2) + b * (y2 + y0) + c) -
        (4 * (y1 ^ 2 + y1 * y0 + y0 ^ 2) + b * (y1 + y0) + c) =
        (y2 - y1) * (4 * (y0 + y1 + y2) + b) := by ring
    rw [hd20, hd10, sub_zero] at hid
    have hsum := (mul_eq_zero.mp hid.symm).resolve_left h21
    linarith
  have hc : c = 4 * (y0 * y1 + y0 * y2 + y1 * y2) := by rw [hb] at hd10; linarith
  have hd : d = -4 * (y0 * y1 * y2) := by rw [hb, hc] at h0; linarith
  intro z
  rw [hb, hc, hd]
  ring

private lemma sum_cube_4_sorted_ge_low {x0 x1 x2 x3 r : ℝ}
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (hS : x0 + x1 + x2 + x3 = 1) (hR : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = r)
    (hr1 : 1 / 4 ≤ r) (hr2 : r ≤ 1 / 3) :
    let t := Real.sqrt (12 * r - 3)
    r ^ 2 + t ^ 2 * (1 - t) * (3 + t) / 144 ≤ x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 := by
  intro t
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 12 * r - 3 := Real.sq_sqrt (by linarith)
  have hr_t : r = (t ^ 2 + 3) / 12 := by linarith
  have ht_le : t ≤ 1 := by nlinarith
  set e2 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
  set e3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
  set e4 := x0 * x1 * x2 * x3
  have he2 : e2 = (1 - r) / 2 := by
    have h2 : 2 * e2 = (x0 + x1 + x2 + x3) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
      dsimp only [e2]; ring
    rw [hS, hR] at h2; linarith
  let Q : ℝ → ℝ := fun z => (z - x0) * (z - x1) * (z - x2) * (z - x3)
  let Q' : ℝ → ℝ := fun z => 4 * z ^ 3 - 3 * z ^ 2 + 2 * e2 * z - e3
  have hQ_eq : ∀ z : ℝ, Q z = z ^ 4 - z ^ 3 + e2 * z ^ 2 - e3 * z + e4 := fun z => by
    have hid : Q z = z ^ 4 - (x0 + x1 + x2 + x3) * z ^ 3 + e2 * z ^ 2 - e3 * z + e4 := by
      dsimp only [Q, e2, e3, e4]; ring
    rw [hid, hS, one_mul]
  have hQ_deriv : ∀ z : ℝ, HasDerivAt Q (Q' z) z := fun z => by
    have hfun : Q = fun w : ℝ => w ^ 4 - w ^ 3 + e2 * w ^ 2 - e3 * w + e4 := by
      ext w; exact hQ_eq w
    rw [hfun]
    have hd4 : HasDerivAt (fun w : ℝ => w ^ 4) (4 * z ^ 3) z := by simpa using hasDerivAt_pow 4 z
    have hd3 : HasDerivAt (fun w : ℝ => w ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
    have hd2 : HasDerivAt (fun w : ℝ => e2 * w ^ 2) (e2 * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul e2
    have hd1 : HasDerivAt (fun w : ℝ => e3 * w) e3 z := by
      simpa using (hasDerivAt_id z).const_mul e3
    have hd0 : HasDerivAt (fun _ : ℝ => e4) 0 z := hasDerivAt_const z e4
    have htot := (((hd4.sub hd3).add hd2).sub hd1).add hd0
    refine htot.congr_deriv ?_
    dsimp only [Q']; ring
  have hQ'_prod : ∀ z : ℝ, Q' z =
      (z - x1) * (z - x2) * (z - x3) + (z - x0) * (z - x2) * (z - x3) +
      (z - x0) * (z - x1) * (z - x3) + (z - x0) * (z - x1) * (z - x2) := fun z => by
    have hid : 4 * z ^ 3 - 3 * (x0 + x1 + x2 + x3) * z ^ 2 + 2 * e2 * z - e3 =
        (z - x1) * (z - x2) * (z - x3) + (z - x0) * (z - x2) * (z - x3) +
        (z - x0) * (z - x1) * (z - x3) + (z - x0) * (z - x1) * (z - x2) := by
      dsimp only [e2, e3]; ring
    dsimp only [Q']
    rw [← hid, hS, mul_one]
  have hrolle_lt : ∀ a b : ℝ, a < b → Q a = 0 → Q b = 0 →
      ∃ y : ℝ, a < y ∧ y < b ∧ Q' y = 0 := by
    intro a b hab ha hb
    have hcont : ContinuousOn Q (Set.Icc a b) :=
      fun w _ => (hQ_deriv w).continuousAt.continuousWithinAt
    have hderiv_on : ∀ w ∈ Set.Ioo a b, HasDerivAt Q (Q' w) w := fun w _ => hQ_deriv w
    obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero hab hcont (ha.trans hb.symm) hderiv_on
    exact ⟨y, hy.1, hy.2, hy0⟩
  have hQx0 : Q x0 = 0 := by simp [Q]
  have hQx1 : Q x1 = 0 := by simp [Q]
  have hQx2 : Q x2 = 0 := by simp [Q]
  have hQx3 : Q x3 = 0 := by simp [Q]
  have hroots : ∃ y0 y1 y2 : ℝ, y0 ≤ y1 ∧ y1 ≤ y2 ∧
      ∀ z : ℝ, Q' z = 4 * (z - y0) * (z - y1) * (z - y2) := by
    rcases eq_or_lt_of_le h01 with h01e | h01l <;>
    rcases eq_or_lt_of_le h12 with h12e | h12l <;>
    rcases eq_or_lt_of_le h23 with h23e | h23l
    · refine ⟨x0, x0, x0, le_refl _, le_refl _, fun z => ?_⟩
      rw [hQ'_prod, h01e, h12e, h23e]; ring
    · refine ⟨x0, x0, (x0 + 3 * x3) / 4, le_refl _, by linarith, fun z => ?_⟩
      rw [hQ'_prod, h01e, h12e]; ring
    · refine ⟨x0, (x0 + x2) / 2, x2, by linarith, by linarith, fun z => ?_⟩
      rw [hQ'_prod, h01e, h23e]; ring
    · obtain ⟨y1, hy1a, hy1b, hQ1⟩ := hrolle_lt x1 x2 h12l hQx1 hQx2
      obtain ⟨y2, hy2a, hy2b, hQ2⟩ := hrolle_lt x2 x3 h23l hQx2 hQx3
      have hQ0 : Q' x0 = 0 := by rw [hQ'_prod, h01e]; ring
      have h0y1 : x0 < y1 := by linarith
      have hy12 : y1 < y2 := by linarith
      refine ⟨x0, y1, y2, h0y1.le, hy12.le, fun z => ?_⟩
      have h0' : 4 * x0 ^ 3 + (-3) * x0 ^ 2 + (2 * e2) * x0 + (-e3) = 0 := by
        dsimp only [Q'] at hQ0; linarith
      have h1' : 4 * y1 ^ 3 + (-3) * y1 ^ 2 + (2 * e2) * y1 + (-e3) = 0 := by
        dsimp only [Q'] at hQ1; linarith
      have h2' : 4 * y2 ^ 3 + (-3) * y2 ^ 2 + (2 * e2) * y2 + (-e3) = 0 := by
        dsimp only [Q'] at hQ2; linarith
      have hcf := cubic_factor_distinct h0y1 hy12 h0' h1' h2' z
      dsimp only [Q']; linarith
    · refine ⟨(3 * x0 + x1) / 4, x1, x1, by linarith, le_refl _, fun z => ?_⟩
      rw [hQ'_prod, h12e, h23e]; ring
    · obtain ⟨y0, hy0a, hy0b, hQ0⟩ := hrolle_lt x0 x1 h01l hQx0 hQx1
      obtain ⟨y2, hy2a, hy2b, hQ2⟩ := hrolle_lt x2 x3 h23l hQx2 hQx3
      have hQ1 : Q' x1 = 0 := by rw [hQ'_prod, h12e]; ring
      have hy01 : y0 < x1 := hy0b
      have h1y2 : x1 < y2 := by linarith
      refine ⟨y0, x1, y2, hy01.le, h1y2.le, fun z => ?_⟩
      have h0' : 4 * y0 ^ 3 + (-3) * y0 ^ 2 + (2 * e2) * y0 + (-e3) = 0 := by
        dsimp only [Q'] at hQ0; linarith
      have h1' : 4 * x1 ^ 3 + (-3) * x1 ^ 2 + (2 * e2) * x1 + (-e3) = 0 := by
        dsimp only [Q'] at hQ1; linarith
      have h2' : 4 * y2 ^ 3 + (-3) * y2 ^ 2 + (2 * e2) * y2 + (-e3) = 0 := by
        dsimp only [Q'] at hQ2; linarith
      have hcf := cubic_factor_distinct hy01 h1y2 h0' h1' h2' z
      dsimp only [Q']; linarith
    · obtain ⟨y0, hy0a, hy0b, hQ0⟩ := hrolle_lt x0 x1 h01l hQx0 hQx1
      obtain ⟨y1, hy1a, hy1b, hQ1⟩ := hrolle_lt x1 x2 h12l hQx1 hQx2
      have hQ2 : Q' x2 = 0 := by rw [hQ'_prod, h23e]; ring
      have hy01 : y0 < y1 := by linarith
      have hy12 : y1 < x2 := hy1b
      refine ⟨y0, y1, x2, hy01.le, hy12.le, fun z => ?_⟩
      have h0' : 4 * y0 ^ 3 + (-3) * y0 ^ 2 + (2 * e2) * y0 + (-e3) = 0 := by
        dsimp only [Q'] at hQ0; linarith
      have h1' : 4 * y1 ^ 3 + (-3) * y1 ^ 2 + (2 * e2) * y1 + (-e3) = 0 := by
        dsimp only [Q'] at hQ1; linarith
      have h2' : 4 * x2 ^ 3 + (-3) * x2 ^ 2 + (2 * e2) * x2 + (-e3) = 0 := by
        dsimp only [Q'] at hQ2; linarith
      have hcf := cubic_factor_distinct hy01 hy12 h0' h1' h2' z
      dsimp only [Q']; linarith
    · obtain ⟨y0, hy0a, hy0b, hQ0⟩ := hrolle_lt x0 x1 h01l hQx0 hQx1
      obtain ⟨y1, hy1a, hy1b, hQ1⟩ := hrolle_lt x1 x2 h12l hQx1 hQx2
      obtain ⟨y2, hy2a, hy2b, hQ2⟩ := hrolle_lt x2 x3 h23l hQx2 hQx3
      have hy01 : y0 < y1 := by linarith
      have hy12 : y1 < y2 := by linarith
      refine ⟨y0, y1, y2, hy01.le, hy12.le, fun z => ?_⟩
      have h0' : 4 * y0 ^ 3 + (-3) * y0 ^ 2 + (2 * e2) * y0 + (-e3) = 0 := by
        dsimp only [Q'] at hQ0; linarith
      have h1' : 4 * y1 ^ 3 + (-3) * y1 ^ 2 + (2 * e2) * y1 + (-e3) = 0 := by
        dsimp only [Q'] at hQ1; linarith
      have h2' : 4 * y2 ^ 3 + (-3) * y2 ^ 2 + (2 * e2) * y2 + (-e3) = 0 := by
        dsimp only [Q'] at hQ2; linarith
      have hcf := cubic_factor_distinct hy01 hy12 h0' h1' h2' z
      dsimp only [Q']; linarith
  obtain ⟨y0, y1, y2, hy01, hy12, hQ'_fact⟩ := hroots
  have hvieta : y0 + y1 + y2 = 3 / 4 ∧ y0 * y1 + y0 * y2 + y1 * y2 = e2 / 2 := by
    have h1 := hQ'_fact 1
    have hm1 := hQ'_fact (-1)
    have h0 := hQ'_fact 0
    dsimp only [Q'] at h1 hm1 h0
    constructor <;> linarith
  set a := (3 + t) / 12
  set a' := (3 - t) / 12
  have ha'a : a' ≤ a := by dsimp only [a, a']; linarith
  have hQ'' : ∀ z : ℝ, 3 * z ^ 2 - (3 / 2 : ℝ) * z + e2 / 2 = 3 * (z - a') * (z - a) := fun z => by
    rw [he2, hr_t]; dsimp only [a, a']; ring
  have hy1_le : (y1 - a') * (y1 - a) ≤ 0 := by
    have h1 : 3 * y1 ^ 2 - (3 / 2 : ℝ) * y1 + e2 / 2 = (y1 - y0) * (y1 - y2) := by
      have hv1 : 3 / 2 = 2 * (y0 + y1 + y2) := by linarith [hvieta.1]
      rw [hv1, ← hvieta.2]; ring
    have h2 : (y1 - y0) * (y1 - y2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith [hQ'' y1]
  have hy2_ge : 0 ≤ (y2 - a') * (y2 - a) := by
    have h1 : 3 * y2 ^ 2 - (3 / 2 : ℝ) * y2 + e2 / 2 = (y2 - y0) * (y2 - y1) := by
      have hv1 : 3 / 2 = 2 * (y0 + y1 + y2) := by linarith [hvieta.1]
      rw [hv1, ← hvieta.2]; ring
    have h2 : 0 ≤ (y2 - y0) * (y2 - y1) := mul_nonneg (by linarith) (by linarith)
    linarith [hQ'' y2]
  have hy1_le_a : y1 ≤ a := by
    by_contra hgt; push Not at hgt
    have h1 : 0 < y1 - a := by linarith
    have h2 : 0 < y1 - a' := by linarith
    linarith [mul_pos h2 h1]
  have ha_le_y2 : a ≤ y2 := by
    by_contra hgt; push Not at hgt
    have h1 : y2 - a < 0 := by linarith
    have ha'_le_y1 : a' ≤ y1 := by
      by_contra hlt; push Not at hlt
      have ha1 : y1 - a' < 0 := by linarith
      have ha2 : y1 - a < 0 := by linarith
      linarith [mul_pos_of_neg_of_neg ha1 ha2]
    by_cases hy2a' : y2 = a'
    · have hsum_le : (3 / 4 : ℝ) ≤ 3 * y2 := by linarith [hvieta.1]
      have ht0 : t ≤ 0 := by rw [hy2a'] at hsum_le; dsimp only [a'] at hsum_le; linarith
      have hda : a ≤ a' := by dsimp only [a, a']; linarith
      linarith
    · have h2 : 0 < y2 - a' := lt_of_le_of_ne (by linarith) (fun h => hy2a' (by linarith))
      linarith [mul_neg_of_pos_of_neg h2 h1]
  have hQ'a : Q' a ≤ 0 := by
    rw [hQ'_fact a]
    have h1 : 0 ≤ 4 * (a - y0) * (a - y1) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  have he3_lb : 4 * a ^ 3 - 3 * a ^ 2 + 2 * e2 * a ≤ e3 := by
    dsimp only [Q'] at hQ'a; linarith
  have hsum_id : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 = 1 - 3 * e2 + 3 * e3 := by
    have hid : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 = (x0 + x1 + x2 + x3) ^ 3 - 3 * (x0 + x1 + x2 + x3) * e2 + 3 * e3 := by
      dsimp only [e2, e3]; ring
    rw [hid, hS]; ring
  have hrhs_id : 1 - 3 * e2 + 3 * (4 * a ^ 3 - 3 * a ^ 2 + 2 * e2 * a) =
      r ^ 2 + t ^ 2 * (1 - t) * (3 + t) / 144 := by
    rw [he2, hr_t]; dsimp only [a]; ring
  linarith

private lemma double_bern_mid_ineq {x0 t : ℝ}
    (hx0 : 0 ≤ x0) (hx14 : x0 ≤ 1 / 4) (ht0 : 0 ≤ t) (ht_ub : t ≤ 1 - 3 * x0) :
    (t ^ 2 + 4 * x0 - 8 * x0 ^ 2) ^ 3 ≤
      (t ^ 3 + x0 * (12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2)) ^ 2 := by
  set M := 1 - 3 * x0
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM5_pos : 0 < M ^ 5 := pow_pos hM_pos 5
  set v := M - t
  have hv0 : 0 ≤ v := by dsimp only [v, M]; linarith
  set y := 4 * x0
  set z := 1 - 4 * x0
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  set b0 : ℝ := 9 * y ^ 2 * z ^ 4 + (25 / 2 : ℝ) * y ^ 3 * z ^ 3 + (105 / 16 : ℝ) * y ^ 4 * z ^ 2 +
    (3 / 2 : ℝ) * y ^ 5 * z + (1 / 8 : ℝ) * y ^ 6
  set b1 : ℝ := 45 * y ^ 2 * z ^ 4 + (125 / 2 : ℝ) * y ^ 3 * z ^ 3 + (525 / 16 : ℝ) * y ^ 4 * z ^ 2 +
    (15 / 2 : ℝ) * y ^ 5 * z + (5 / 8 : ℝ) * y ^ 6
  set b2 : ℝ := 78 * y ^ 2 * z ^ 4 + (437 / 4 : ℝ) * y ^ 3 * z ^ 3 +
    (231 / 4 : ℝ) * y ^ 4 * z ^ 2 + (849 / 64 : ℝ) * y ^ 5 * z + (71 / 64 : ℝ) * y ^ 6
  set b3 : ℝ := 6 * y * z ^ 5 + 63 * y ^ 2 * z ^ 4 + (333 / 4 : ℝ) * y ^ 3 * z ^ 3 +
    (699 / 16 : ℝ) * y ^ 4 * z ^ 2 + (1287 / 128 : ℝ) * y ^ 5 * z + (27 / 32 : ℝ) * y ^ 6
  set b4 : ℝ := 9 * y * z ^ 5 + (99 / 4 : ℝ) * y ^ 2 * z ^ 4 + (207 / 8 : ℝ) * y ^ 3 * z ^ 3 +
    (405 / 32 : ℝ) * y ^ 4 * z ^ 2 + (729 / 256 : ℝ) * y ^ 5 * z + (243 / 1024 : ℝ) * y ^ 6
  have hnn : 0 ≤ b0 * v ^ 5 + b1 * t * v ^ 4 + b2 * t ^ 2 * v ^ 3 + b3 * t ^ 3 * v ^ 2 +
      b4 * t ^ 4 * v := by
    have hb0 : 0 ≤ b0 := by dsimp only [b0]; positivity
    have hb1 : 0 ≤ b1 := by dsimp only [b1]; positivity
    have hb2 : 0 ≤ b2 := by dsimp only [b2]; positivity
    have hb3 : 0 ≤ b3 := by dsimp only [b3]; positivity
    have hb4 : 0 ≤ b4 := by dsimp only [b4]; positivity
    positivity
  have hid : M ^ 5 * ((t ^ 3 + x0 * (12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2)) ^ 2 -
      (t ^ 2 + 4 * x0 - 8 * x0 ^ 2) ^ 3) =
      b0 * v ^ 5 + b1 * t * v ^ 4 + b2 * t ^ 2 * v ^ 3 + b3 * t ^ 3 * v ^ 2 +
        b4 * t ^ 4 * v := by
    dsimp only [M, v, y, z, b0, b1, b2, b3, b4]
    ring
  have hprod : 0 ≤ M ^ 5 * ((t ^ 3 + x0 * (12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2)) ^ 2 -
      (t ^ 2 + 4 * x0 - 8 * x0 ^ 2) ^ 3) := by linarith
  have hdiff : 0 ≤ (t ^ 3 + x0 * (12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2)) ^ 2 -
      (t ^ 2 + 4 * x0 - 8 * x0 ^ 2) ^ 3 :=
    nonneg_of_mul_nonneg_right hprod hM5_pos
  linarith

private lemma sum_cube_4_sorted_ge_mid {x0 x1 x2 x3 r : ℝ}
    (hx0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (hS : x0 + x1 + x2 + x3 = 1) (hR : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = r)
    (hr1 : 1 / 3 ≤ r) (hr2 : r ≤ 1 / 2) :
    let t := Real.sqrt (6 * r - 2)
    r ^ 2 + t ^ 2 * (1 - t) * (2 + t) / 36 ≤ x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 := by
  intro t
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 6 * r - 2 := Real.sq_sqrt (by linarith)
  have hr_t : r = (t ^ 2 + 2) / 6 := by linarith
  have ht_le : t ≤ 1 := by nlinarith
  have hx14 : x0 ≤ 1 / 4 := by linarith
  set S := x1 + x2 + x3
  set R3 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2
  have hS_eq : S = 1 - x0 := by dsimp only [S]; linarith
  have hR3_eq : R3 = r - x0 ^ 2 := by dsimp only [R3]; linarith
  have hS_pos : 0 < S := by rw [hS_eq]; linarith
  have hR3_lo : S ^ 2 / 3 ≤ R3 := by
    have hcs : S ^ 2 ≤ 3 * R3 := by
      have hid : 3 * R3 - S ^ 2 = (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x2 - x3) ^ 2 := by
        dsimp only [S, R3]; ring
      linarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3)]
    linarith
  have hm3_id : r ^ 2 + t ^ 2 * (1 - t) * (2 + t) / 36 = r - 2 / 9 - t ^ 3 / 36 := by
    rw [hr_t]; ring
  rw [hm3_id]
  rcases le_total R3 (S ^ 2 / 2) with hR3_mid | hR3_hi
  · have h3 := sum_cube_3_sorted_ge_mid h12 h23 hS_pos rfl rfl hR3_lo hR3_mid
    dsimp only at h3
    set σ := Real.sqrt (6 * R3 - 2 * S ^ 2)
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ2 : σ ^ 2 = t ^ 2 + 4 * x0 - 8 * x0 ^ 2 := by
      rw [Real.sq_sqrt (by linarith), hR3_eq, hS_eq, hr_t]; ring
    have ht_ub : t ≤ 1 - 3 * x0 := by
      have hσ_le : σ ^ 2 ≤ S ^ 2 := by
        have hsqσ : σ ^ 2 = 6 * R3 - 2 * S ^ 2 := Real.sq_sqrt (by linarith only [hR3_lo])
        linarith only [hsqσ, hR3_mid]
      have hdiff : (1 - 3 * x0) ^ 2 - t ^ 2 = S ^ 2 - σ ^ 2 := by
        rw [hS_eq, hσ2]; ring
      have h13 : 0 ≤ 1 - 3 * x0 := by linarith only [hx14]
      nlinarith only [ht_nn, h13, hdiff, hσ_le]
    set rhs := t ^ 3 + x0 * (12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2)
    have hrhs_nn : 0 ≤ rhs := by
      have hfac : 12 - 6 * t ^ 2 - 60 * x0 + 80 * x0 ^ 2 =
          6 - 24 * x0 + 26 * x0 ^ 2 + 6 * ((1 - 3 * x0) ^ 2 - t ^ 2) := by ring
      have h13 : 0 ≤ 1 - 3 * x0 := by linarith only [hx14]
      have hsq : 0 ≤ (1 - 3 * x0) ^ 2 - t ^ 2 := by nlinarith only [ht_nn, ht_ub, h13]
      have hlin : 0 ≤ 6 - 24 * x0 + 26 * x0 ^ 2 := by nlinarith only [hx0, hx14]
      dsimp only [rhs]; rw [hfac]; positivity
    have hσ3_le : σ ^ 3 ≤ rhs := by
      have hsq := double_bern_mid_ineq hx0 hx14 ht_nn ht_ub
      have h6 : (σ ^ 3) ^ 2 ≤ rhs ^ 2 := by
        calc (σ ^ 3) ^ 2 = (σ ^ 2) ^ 3 := by ring
          _ = (t ^ 2 + 4 * x0 - 8 * x0 ^ 2) ^ 3 := by rw [hσ2]
          _ ≤ rhs ^ 2 := hsq
      nlinarith only [pow_nonneg hσ_nn 3, hrhs_nn, h6]
    have halg : x0 ^ 3 + S * R3 - 2 / 9 * S ^ 3 - σ ^ 3 / 36 - (r - 2 / 9 - t ^ 3 / 36) =
        (rhs - σ ^ 3) / 36 := by
      rw [hS_eq, hR3_eq]; dsimp only [rhs]; rw [hr_t]; ring
    linarith only [h3, halg, hσ3_le]
  · have hx1 : 0 ≤ x1 := by linarith only [hx0, h01]
    have hx2 : 0 ≤ x2 := by linarith only [hx1, h12]
    have hx3 : 0 ≤ x3 := by linarith only [hx2, h23]
    have h3 := sum_cube_3_ge_half hx1 hx2 hx3 rfl rfl
    have ht_lb : 1 - 3 * x0 ≤ t := by
      have h1 : (1 - 3 * x0) ^ 2 ≤ t ^ 2 := by
        have hid : t ^ 2 - (1 - 3 * x0) ^ 2 = 6 * R3 - 3 * S ^ 2 := by
          rw [ht2, hR3_eq, hS_eq]; ring
        linarith only [hid, hR3_hi]
      have h13 : 0 ≤ 1 - 3 * x0 := by linarith only [hx14]
      nlinarith only [ht_nn, h13, h1]
    have hcaseA : 0 ≤ (t - (1 - 3 * x0)) * (t + 2 - 6 * x0) ^ 2 := by
      have : 0 ≤ t - (1 - 3 * x0) := by linarith only [ht_lb]
      positivity
    have halg : 36 * (x0 ^ 3 + S * (3 * R3 - S ^ 2) / 2 - (r - 2 / 9 - t ^ 3 / 36)) =
        (t - (1 - 3 * x0)) * (t + 2 - 6 * x0) ^ 2 := by
      rw [hS_eq, hR3_eq, hr_t]; ring
    linarith only [h3, halg, hcaseA]

private lemma sum_cube_4_ge_sorted {x0 x1 x2 x3 : ℝ}
    (hx0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (hS : x0 + x1 + x2 + x3 = 1) :
    let r := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    1 / 4 ≤ r ∧ r ≤ 1 ∧ r ^ 2 + g3 r ≤ x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 := by
  intro r
  have hx1 : 0 ≤ x1 := by linarith
  have hx2 : 0 ≤ x2 := by linarith
  have hx3 : 0 ≤ x3 := by linarith
  have hr14 : 1 / 4 ≤ r := by
    have hid : 4 * r - (x0 + x1 + x2 + x3) ^ 2 = (x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 +
        (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x2 - x3) ^ 2 := by
      dsimp only [r]; ring
    rw [hS, one_pow] at hid
    have hnn : 0 ≤ 4 * r - 1 := by
      rw [hid]; positivity
    linarith
  have hr1 : r ≤ 1 := by
    have hid : (x0 + x1 + x2 + x3) ^ 2 - r = 2 * (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) := by
      dsimp only [r]; ring
    rw [hS, one_pow] at hid
    have hnn : 0 ≤ 1 - r := by rw [hid]; positivity
    linarith
  refine ⟨hr14, hr1, ?_⟩
  rcases eq_or_lt_of_le hr14 with hr_eq14 | hr_gt14
  · have h0 : x0 = x1 ∧ x1 = x2 ∧ x2 = x3 := by
      have hid : 4 * r - (x0 + x1 + x2 + x3) ^ 2 = (x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 +
          (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x2 - x3) ^ 2 := by
        dsimp only [r]; ring
      rw [hS, one_pow] at hid
      have hzero : (x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 +
          (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x2 - x3) ^ 2 = 0 := by linarith
      have hs01 : (x0 - x1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x0 - x2), sq_nonneg (x0 - x3),
          sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3)]
      have hs12 : (x1 - x2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2),
          sq_nonneg (x0 - x3), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3)]
      have hs23 : (x2 - x3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2),
          sq_nonneg (x0 - x3), sq_nonneg (x1 - x2), sq_nonneg (x1 - x3)]
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hs01), sub_eq_zero.mp (sq_eq_zero_iff.mp hs12),
        sub_eq_zero.mp (sq_eq_zero_iff.mp hs23)⟩
    have hx_val : x0 = 1 / 4 ∧ x1 = 1 / 4 ∧ x2 = 1 / 4 ∧ x3 = 1 / 4 := by
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [← hr_eq14, show g3 (1 / 4) = 0 by unfold g3; rw [if_pos (le_refl _)]]
    rw [hx_val.1, hx_val.2.1, hx_val.2.2.1, hx_val.2.2.2]
    norm_num
  · rcases le_or_gt r (1 / 3) with hr13 | hr13
    · have hg : g3 r = Real.sqrt (12 * r - 3) ^ 2 * (1 - Real.sqrt (12 * r - 3)) *
          (3 + Real.sqrt (12 * r - 3)) / 144 := by
        unfold g3; rw [if_neg (by linarith), if_pos hr13]
      rw [hg]
      exact sum_cube_4_sorted_ge_low h01 h12 h23 hS rfl hr14 hr13
    · rcases le_or_gt r (1 / 2) with hr12 | hr12
      · have hg : g3 r = Real.sqrt (6 * r - 2) ^ 2 * (1 - Real.sqrt (6 * r - 2)) *
            (2 + Real.sqrt (6 * r - 2)) / 36 := by
          unfold g3; rw [if_neg (by linarith), if_neg (by linarith), if_pos hr12]
        rw [hg]
        exact sum_cube_4_sorted_ge_mid hx0 h01 h12 h23 hS rfl hr13.le hr12
      · rw [g3_eq_B3 hr12.le hr1]
        have hid : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 -
            (3 * (x0 + x1 + x2 + x3) * r - (x0 + x1 + x2 + x3) ^ 3) / 2 =
            3 * (x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3) := by
          dsimp only [r]; ring
        rw [hS, mul_one, one_pow] at hid
        have hnn : 0 ≤ 3 * (x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3) := by
          positivity
        have hlin : r ^ 2 + (r - 1 / 2) * (1 - r) = (3 * r - 1) / 2 := by ring
        linarith

private lemma sort4_exists (a b c d : ℝ) :
    ∃ p q s t : ℝ, p ≤ q ∧ q ≤ s ∧ s ≤ t ∧
      p + q + s + t = a + b + c + d ∧
      p ^ 2 + q ^ 2 + s ^ 2 + t ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      p ^ 3 + q ^ 3 + s ^ 3 + t ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ∧
      (0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ p) := by
  have h2 : ∀ u v : ℝ, ∃ p q : ℝ, p ≤ q ∧ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) := fun u v => by
    rcases le_total u v with huv | hvu
    · exact ⟨u, v, huv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, hvu, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨u0, u1, hu01, h01⟩ := h2 a b
  obtain ⟨v0, v1, hv01, h23⟩ := h2 c d
  obtain ⟨p, q0, hpq0, h_uv⟩ := h2 u0 v0
  obtain ⟨s0, t, hs0t, h_uv2⟩ := h2 u1 v1
  obtain ⟨q, s, hqs, h_qs⟩ := h2 q0 s0
  have hp0 : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ p := by
    intro ha hb hc hd
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact ha | exact hb | exact hc | exact hd
  refine ⟨p, q, s, t, ?_, hqs, ?_, ?_, ?_, ?_, hp0⟩ <;>
  · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h_uv2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h_qs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    linarith

/-- **Lemma L4(a):** Exact `4`-simplex cubic minimum `r^2 + g_3(r) ≤ ∑_{j=0}^3 x_j^3`. -/
theorem sum_cube_ge_m3 {x : Fin 4 → ℝ} (hx : ∀ j : Fin 4, 0 ≤ x j)
    (hsum : ∑ j : Fin 4, x j = 1) :
    let r := ∑ j : Fin 4, (x j) ^ 2
    1 / 4 ≤ r ∧ r ≤ 1 ∧ r ^ 2 + g3 r ≤ ∑ j : Fin 4, (x j) ^ 3 := by
  intro r
  simp only [Fin.sum_univ_four] at hsum ⊢
  obtain ⟨p, q, s, t, hpq, hqs, hst, hs1, hs2, hs3, hp0⟩ :=
    sort4_exists (x 0) (x 1) (x 2) (x 3)
  have hp_nn : 0 ≤ p := hp0 (hx 0) (hx 1) (hx 2) (hx 3)
  have hS : p + q + s + t = 1 := by linarith
  have hmain := sum_cube_4_ge_sorted hp_nn hpq hqs hst hS
  dsimp only at hmain
  have hr_eq : r = p ^ 2 + q ^ 2 + s ^ 2 + t ^ 2 := by
    dsimp only [r]; simp only [Fin.sum_univ_four]; linarith
  rw [hr_eq]
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  linarith [hmain.2.2]

/-- **Lemma L4(b):** Exact row-simplex lower bound on `bernA2 A`:
`s^2 / 4 + K / 4 + 1/2 ∑_i g_3(r_i) + u / 4 - 3/2 * Q(Y) ≤ bernA2 A`. -/
theorem bernA2_ge_row_m3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (walshS A) ^ 2 / 4 + walshK A / 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 4, g3 (∑ j : Fin 4, (A i j) ^ 2) +
        walshU A / 4 - 3 / 2 * Qmat (walshY A) ≤ bernA2 A := by
  have hperY : (3 / 4 : ℝ) * (walshY A).permanent =
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 - 1 / 8 - 3 / 8 * walshS A := by
    have h := bernA1_eq hA
    have hc := bernA1_eq_sum_cubes hA
    linarith
  have hrow : ∑ i : Fin 4, ((∑ j : Fin 4, (A i j) ^ 2) ^ 2 + g3 (∑ j : Fin 4, (A i j) ^ 2)) ≤
      ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 :=
    Finset.sum_le_sum fun i _ => (sum_cube_ge_m3 (fun j => hA.nonneg i j) (hA.row_sum i)).2.2
  rw [Finset.sum_add_distrib, row_sq_sum_eq hA] at hrow
  rw [bernA2_eq hA, hperY]
  linarith

/-- Auxiliary function `ψ(R) = R^2 / 4 - 3/2 * q*(R)` appearing in `H_3`. -/
noncomputable def psiH3 (R : ℝ) : ℝ := R ^ 2 / 4 - 3 / 2 * qStar R

/-- **Lemma L4(c):** Monotonic `H_3` global lower bound:
`(2 s^2 + 5 s - 6) / 16 + K / 4 + ψ(Z₀₀) + ψ(Z₁₁) + ψ(Z₂₂) ≤ bernA2 A`. -/
theorem bernA2_ge_H3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    (2 * (walshS A) ^ 2 + 5 * walshS A - 6) / 16 + walshK A / 4 +
        psiH3 (walshZ A 0 0) + psiH3 (walshZ A 1 1) + psiH3 (walshZ A 2 2) ≤ bernA2 A := by
  have hgB3 : ∑ i : Fin 4, ((∑ j : Fin 4, (A i j) ^ 2 - 1 / 2) * (1 - ∑ j : Fin 4, (A i j) ^ 2)) ≤
      ∑ i : Fin 4, g3 (∑ j : Fin 4, (A i j) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := sum_cube_ge_m3 (fun j => hA.nonneg i j) (hA.row_sum i)
    exact g3_ge_B3_all hb.1 hb.2.1
  have hsum_r : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2 = 1 + walshS A := by
    have hE : ∀ i j : Fin 4, (A i j) ^ 2 = 1 / 16 + 1 / 2 * (A - J_mat 4) i j + ((A - J_mat 4) i j) ^ 2 := by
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
  have hQc := Qcol_le_eighth_s hA
  have hQ : Qmat (walshY A) ≤
      qStar (walshZ A 0 0) + qStar (walshZ A 1 1) + qStar (walshZ A 2 2) + walshS A / 8 := by
    change Qrow (walshY A) + Qcol (walshY A) ≤ _
    simp only [Fin.sum_univ_three] at hQr
    linarith
  have hm3 := bernA2_ge_row_m3 hA
  have hUDK := walshU_eq_D_add_K A
  have hD : walshD A = (walshZ A 0 0) ^ 2 + (walshZ A 1 1) ^ 2 + (walshZ A 2 2) ^ 2 := rfl
  unfold psiH3
  linarith

end MincProblem8
