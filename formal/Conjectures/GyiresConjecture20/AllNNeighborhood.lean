import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Conjectures.GyiresConjecture20.UniformId
import Conjectures.GyiresConjecture20.GaussianMother
import Conjectures.GyiresConjecture20.SubmatrixPerm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: Quantitative All-`n` Neighborhood Around `J_n` (Lemma L10 & Theorem T5)

This module completes the Track A1 all-`n` suite by importing and re-exporting:
- **Theorem T3 & Corollary C3.1** (`UniformId.lean`),
- **Theorem T6 & Lemma L11** (`GaussianMother.lean`),
- **Lemmas L6–L9** (`SubmatrixPerm.lean`),

and proving:
- **Lemma L10 (`tail_bound_frob`, `tail_bound_frob_ge5`, `tail_bound_schatten1`):**
  Frobenius `n^(1/4)` tail bound and dimension-independent Schatten-1 tail bound on `c_{n,k} |T_k(X)|`.
- **Theorem T5 (`gyires_neighborhood_frob`, `gyires_neighborhood_schatten1`,
  `gyires_neighborhood_lowRank`):**
  For all `n ≥ 4` and `A = J_n + X ∈ Ω_n` with `ρ = ‖X‖_F > 0`:
  1. If `ρ ≤ (1 / 10) * n^(-5/12)`, then `Φ(A)^2 - Φ(A Aᵀ) > (1 / 4) * ρ^2 > 0`, hence strict
     `gyiresSingleTerm A` and strict `gyiresConj20 A`.
  2. If `ρ ≤ 1 / 20` and `‖X‖_{S_1} ≤ (1 / 10) * ρ^(2/5)`, then `Φ(A)^2 - Φ(A Aᵀ) > (1 / 2) * ρ^2 > 0`,
     hence strict `gyiresSingleTerm A` and strict `gyiresConj20 A`.
  3. Low-rank corollary: if `A.rank ≤ r + 1` (`r ≥ 1`) and `0 < ρ ≤ (1 / 50) * r^(-5/6)`, then
     strict `gyiresSingleTerm A` and strict `gyiresConj20 A` hold independently of `n`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Section 1: Exact Rational Bounds on `e` and Elementary Geometric-Sum Helpers -/

lemma exp_one_lt_68_div_25 : Real.exp 1 < 68 / 25 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma sqrt_exp_one_lt : Real.sqrt (Real.exp 1) < 17 / 10 := by
  have h1 : Real.exp 1 < (17 / 10 : ℝ) ^ 2 := by
    have := exp_one_lt_68_div_25; norm_num at this ⊢; linarith
  have h2 := Real.sqrt_lt_sqrt (Real.exp_pos 1).le h1
  rwa [Real.sqrt_sq (by norm_num)] at h2

lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := by linarith
  have hrew : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
    field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) h1q.le

lemma posSemidef_mul_transpose_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (X * Xᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((Xᵀ *ᵥ v) i)

/-- The Schatten-1 (nuclear) norm `‖X‖_{S_1} = ∑ i, √λ_i(X Xᵀ)` of a real `n × n` matrix. -/
noncomputable def schatten1Norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, Real.sqrt ((posSemidef_mul_transpose_self X).isHermitian.eigenvalues i)

lemma schatten1Norm_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ schatten1Norm X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-! ## Section 2: Lemma L10 — Frobenius and Schatten-1 Tail Bounds -/

/-- Lemma L10(1a): General Frobenius `n^(1/4)` tail bound on `c_{n,k} |T_k(X)|`. -/
theorem tail_bound_frob {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    let ρ := Real.sqrt (frobNormSq X)
    c_nk n k * |T_k X k| ≤
      Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
        ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) * ρ ^ k := by
  intro ρ
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  set P := (1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n
  have hP_symm : Pᵀ = P := by rw [Matrix.transpose_sub, Matrix.transpose_one, J_mat_transpose]
  have hP_idem : P * Pᵀ = P := by
    rw [hP_symm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      J_mat_mul_self hn_pos]
    abel
  have hXP : X * Pᵀ = X := by
    rw [hP_symm, Matrix.mul_sub, Matrix.mul_one]
    have hXJ : X * J_mat n = 0 := by
      ext i j; simp [Matrix.mul_apply, J_mat_apply, ← Finset.sum_mul, hrow]
    rw [hXJ, sub_zero]
  have hCS : (T_k X k) ^ 2 ≤ T_k (X * Xᵀ) k * T_k P k := by
    have h := T_k_mul_transpose_sq_le k X P
    rwa [hXP, hP_idem] at h
  have hc_bounds := c_nk_bounds hk1 hkn
  have hc_pos : 0 < c_nk n k := lt_of_lt_of_le zero_lt_one hc_bounds.1
  have hYrow : ∀ i : Fin n, ∑ j : Fin n, (X * Xᵀ) i j = 0 := by
    intro i
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  have hL7 := (T_k_posSemidef_zeroSum_le hk1 hkn (posSemidef_mul_transpose_self X) hYrow).2
  have htr : (X * Xᵀ).trace = ρ ^ 2 := by
    rw [← frobNormSq_eq_trace_mul_transpose, Real.sq_sqrt (frobNormSq_nonneg X)]
  rw [htr, ← pow_mul] at hL7
  have hL9 := c_nk_mul_T_k_I_sub_J_le hk1 hkn
  have hTP_nn : 0 ≤ T_k P k := by rw [← hP_idem]; exact T_k_mul_transpose_self_nonneg k P
  have hTXX_nn : 0 ≤ T_k (X * Xᵀ) k := T_k_mul_transpose_self_nonneg k X
  -- Bound `(c_{n,k} * |T_k X k|)^2 ≤ c_{n,k} * (c_{n,k} * T_k P k) * T_k (X * Xᵀ) k`.
  have hsq_le :
      (c_nk n k * |T_k X k|) ^ 2 ≤
      (Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
        ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) * ρ ^ k) ^ 2 := by
    have h1 : (c_nk n k * |T_k X k|) ^ 2 ≤ c_nk n k * (c_nk n k * T_k P k) * T_k (X * Xᵀ) k := by
      have heq : (c_nk n k * |T_k X k|) ^ 2 = (c_nk n k) ^ 2 * (T_k X k) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hCS (sq_nonneg (c_nk n k))
      linarith
    have h2 : c_nk n k * (c_nk n k * T_k P k) * T_k (X * Xᵀ) k ≤
        (Real.exp 1) ^ k *
          ((4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2)) *
          (Real.exp 1 * Real.sqrt (k : ℝ) * ρ ^ (2 * k)) := by
      have ha : c_nk n k * (c_nk n k * T_k P k) ≤
          (Real.exp 1) ^ k * (4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) :=
        mul_le_mul hc_bounds.2 hL9 (mul_nonneg hc_pos.le hTP_nn) (by positivity)
      exact mul_le_mul ha hL7 hTXX_nn (by positivity)
    have hrhs_eq :
        (Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
          ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) * ρ ^ k) ^ 2 =
        (Real.exp 1) ^ k *
          ((4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2)) *
          (Real.exp 1 * Real.sqrt (k : ℝ) * ρ ^ (2 * k)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le, ← pow_mul, mul_comm k 2]
      have hk_sq : ((k : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkR.le, Real.sqrt_eq_rpow]
        norm_num
      have hbase_pos : 0 < 4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ) := by positivity
      have hpow_sq :
          ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) ^ 2 =
          (Real.exp 1) ^ k * (4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
        have hexp_eq : ((k : ℝ) / 4) * ((2 : ℕ) : ℝ) = (k : ℝ) / 2 := by push_cast; ring
        rw [hexp_eq]
        have hsplit : 4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ) =
            Real.exp 2 * (4 * Real.exp (3 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) := by
          have : Real.exp (11 / 4 : ℝ) = Real.exp 2 * Real.exp (3 / 4 : ℝ) := by
            rw [← Real.exp_add]; congr 1; norm_num
          rw [this]; ring
        rw [hsplit, Real.mul_rpow (Real.exp_pos 2).le (by positivity), ← Real.exp_mul]
        have h2k : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
        rw [h2k, show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]]
      rw [hk_sq, hpow_sq]
      ring
    linarith
  have hlhs_nn : 0 ≤ c_nk n k * |T_k X k| := mul_nonneg hc_pos.le (abs_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
      ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) * ρ ^ k := by positivity
  nlinarith

/-- Lemma L10(1b): Simplified Frobenius tail bound for `k ≥ 5`:
`c_{n,k} * |T_k(X)| ≤ √e * k^(1/4) * (2 * n^(1/4) * ρ)^k`. -/
theorem tail_bound_frob_ge5 {n k : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    let ρ := Real.sqrt (frobNormSq X)
    c_nk n k * |T_k X k| ≤
      Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
        (2 * (n : ℝ) ^ (1 / 4 : ℝ) * ρ) ^ k := by
  intro ρ
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1 := tail_bound_frob (by omega : 1 ≤ k) hkn hrow hcol
  -- Show `(4 * e^(11/4) / k)^(1/4) ≤ 2` since `e^11 < (68/25)^11 < 20^4` and `k ≥ 5`.
  have he11_lt : Real.exp 11 < 20 ^ 4 := by
    have h11 : Real.exp (11 : ℝ) = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h11]
    calc (Real.exp 1) ^ 11 < (68 / 25 : ℝ) ^ 11 :=
          pow_lt_pow_left₀ exp_one_lt_68_div_25 (Real.exp_pos 1).le (by norm_num)
      _ < 20 ^ 4 := by norm_num
  have hbase_le : 4 * Real.exp (11 / 4 : ℝ) / (k : ℝ) ≤ 16 := by
    have hk5R : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have h4pow : (Real.exp (11 / 4 : ℝ)) ^ 4 < 20 ^ 4 := by
      have : (Real.exp (11 / 4 : ℝ)) ^ 4 = Real.exp 11 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rwa [this]
    have he114_lt : Real.exp (11 / 4 : ℝ) < 20 := by
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    calc 4 * Real.exp (11 / 4 : ℝ) / (k : ℝ)
        ≤ 4 * Real.exp (11 / 4 : ℝ) / 5 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hk5R
      _ ≤ 4 * 20 / 5 := by linarith
      _ = 16 := by norm_num
  have hrpow_le :
      (4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4) ≤
      (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ k := by
    have hle1 : 4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ) ≤ 16 * (n : ℝ) := by
      have hrew : 4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ) =
          (4 * Real.exp (11 / 4 : ℝ) / (k : ℝ)) * (n : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hbase_le hnR.le
    calc (4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)
        ≤ (16 * (n : ℝ)) ^ ((k : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hle1 (by positivity)
      _ = (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ k := by
          rw [Real.mul_rpow (by norm_num) hnR.le, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
            ← Real.rpow_mul hnR.le]
          have h16 : (16 : ℝ) ^ ((k : ℝ) / 4) = 2 ^ k := by
            have : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
            rw [this, ← Real.rpow_mul (by norm_num)]
            have hexp : (4 : ℝ) * ((k : ℝ) / 4) = (k : ℝ) := by ring
            rw [hexp, Real.rpow_natCast]
          have hexp2 : (1 / 4 : ℝ) * (k : ℝ) = (k : ℝ) / 4 := by ring
          rw [h16, hexp2]
  have hmul :
      Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
        ((4 * Real.exp (11 / 4 : ℝ) * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 4)) * ρ ^ k ≤
      Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) *
        (2 * (n : ℝ) ^ (1 / 4 : ℝ) * ρ) ^ k := by
    rw [mul_pow (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ρ k]
    have hnn : 0 ≤ Real.sqrt (Real.exp 1) * ((k : ℝ) ^ (1 / 4 : ℝ)) := by positivity
    have hρk : 0 ≤ ρ ^ k := pow_nonneg (Real.sqrt_nonneg _) k
    nlinarith [mul_le_mul_of_nonneg_left hrpow_le hnn,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hnn) hρk]
  exact h1.trans hmul

/-- Spectral SVD split: every zero-row/col-sum matrix `X` factors as `X = A₁ * B₁ᵀ` where
`A₁ * A₁ᵀ` and `B₁ * B₁ᵀ` are zero-sum PSD matrices with trace equal to `schatten1Norm X`. -/
lemma exists_svd_split_zeroSum {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    ∃ A₁ B₁ : Matrix (Fin n) (Fin n) ℝ,
      X = A₁ * B₁ᵀ ∧
      (∀ i : Fin n, ∑ j : Fin n, (A₁ * A₁ᵀ) i j = 0) ∧
      (∀ i : Fin n, ∑ j : Fin n, (B₁ * B₁ᵀ) i j = 0) ∧
      (A₁ * A₁ᵀ).trace = schatten1Norm X ∧
      (B₁ * B₁ᵀ).trace = schatten1Norm X := by
  classical
  have hH_psd := posSemidef_mul_transpose_self X
  let U : Matrix (Fin n) (Fin n) ℝ := hH_psd.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hH_psd.isHermitian.eigenvalues
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := hH_psd.eigenvalues_nonneg
  have hspec : X * Xᵀ = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_psd.isHermitian.spectral_theorem
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH_psd.isHermitian.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH_psd.isHermitian.eigenvectorUnitary
  let D1 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Real.sqrt (Real.sqrt (lam i))
  let D2 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i => if lam i = 0 then 0 else 1 / Real.sqrt (Real.sqrt (lam i))
  have hD1T : D1ᵀ = D1 := Matrix.diagonal_transpose _
  have hD2T : D2ᵀ = D2 := Matrix.diagonal_transpose _
  let A₁ : Matrix (Fin n) (Fin n) ℝ := U * D1
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Xᵀ * U * D2
  refine ⟨A₁, B₁, ?_, ?_, ?_, ?_, ?_⟩
  · -- Prove `X = A₁ * B₁ᵀ` via `frobNormSq (X - A₁ * B₁ᵀ) = 0`.
    let Dind : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => if lam i = 0 then 0 else 1
    have hD1D2 : D1 * D2 = Dind := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : lam i = 0
      · simp [hi]
      · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
        have hsq : Real.sqrt (Real.sqrt (lam i)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
        simp [hi, hsq]
    have hABT : A₁ * B₁ᵀ = (U * Dind * Uᵀ) * X := by
      calc A₁ * B₁ᵀ = (U * D1) * (D2ᵀ * Uᵀ * X) := by
            simp only [A₁, B₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = U * (D1 * D2) * Uᵀ * X := by
            rw [hD2T]; simp only [Matrix.mul_assoc]
        _ = (U * Dind * Uᵀ) * X := by rw [hD1D2]
    set Z := X - A₁ * B₁ᵀ
    have hZ_eq : Z = (U * (1 - Dind) * Uᵀ) * X := by
      dsimp only [Z]
      rw [hABT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUT, Matrix.sub_mul, Matrix.one_mul]
    have hZZT : Z * Zᵀ = 0 := by
      have h1D_symm : (1 - Dind)ᵀ = 1 - Dind := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.diagonal_transpose]
      have hker : (1 - Dind) * Matrix.diagonal lam * (1 - Dind) = 0 := by
        have h1 : (1 - Dind) * Matrix.diagonal lam = 0 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal, Dind]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj
            by_cases hik : i = k
            · subst hik
              by_cases hl : lam i = 0 <;> simp [hl]
            · simp [hik]
          · simp [hkj]
        rw [h1, Matrix.zero_mul]
      calc Z * Zᵀ
          = (U * (1 - Dind) * Uᵀ * X) * (Xᵀ * (U * (1 - Dind)ᵀ * Uᵀ)) := by
              rw [hZ_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
        _ = U * (1 - Dind) * Uᵀ * (X * Xᵀ) * U * (1 - Dind) * Uᵀ := by
              rw [h1D_symm]; simp only [Matrix.mul_assoc]
        _ = U * (1 - Dind) * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * (1 - Dind) * Uᵀ := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * ((1 - Dind) * Matrix.diagonal lam * (1 - Dind)) * Uᵀ := by
              simp only [hUTU, Matrix.mul_one, Matrix.mul_assoc]
        _ = 0 := by rw [hker, Matrix.mul_zero, Matrix.zero_mul]
    have hZ0 : Z = 0 := (frobNormSq_eq_zero_iff Z).mp (by rw [frobNormSq_eq_trace_mul_transpose, hZZT, Matrix.trace_zero])
    exact (sub_eq_zero.mp hZ0)
  · -- Prove `(A₁ * A₁ᵀ)` has zero row sums via `1ᵀ (X Xᵀ) 1 = 0`.
    have hAAT : A₁ * A₁ᵀ = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
      have hD1sq : D1 * D1 = Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
      calc A₁ * A₁ᵀ = U * (D1 * D1) * Uᵀ := by
            simp only [A₁, Matrix.transpose_mul, hD1T, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by rw [hD1sq]
    -- Show `∀ k, lam k * (∑ j, U j k)^2 = 0` from `∑ i j, (X Xᵀ) i j = 0`.
    have hcol_ortho : ∀ k : Fin n, lam k = 0 ∨ ∑ j : Fin n, U j k = 0 := by
      have htot : ∑ k : Fin n, lam k * (∑ j : Fin n, U j k) ^ 2 = 0 := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, (X * Xᵀ) i j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
        have h2 : ∑ i : Fin n, ∑ j : Fin n, (X * Xᵀ) i j =
            ∑ k : Fin n, lam k * (∑ j : Fin n, U j k) ^ 2 := by
          rw [hspec]
          have hentry (i j : Fin n) :
              (U * Matrix.diagonal lam * Uᵀ) i j = ∑ k : Fin n, lam k * U i k * U j k := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
          simp_rw [hentry]
          have hsw1 :
              ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, lam k * U i k * U j k =
              ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, lam k * U i k * U j k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have hsw2 :
              ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, lam k * U i k * U j k =
              ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, lam k * U i k * U j k := Finset.sum_comm
          rw [hsw1, hsw2]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      intro k
      have hk0 : lam k * (∑ j : Fin n, U j k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hlam_nn r) (sq_nonneg _)).mp
          htot k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hk0 with hl | hs
      · left; exact hl
      · right; exact sq_eq_zero_iff.mp hs
    intro i
    rw [hAAT]
    have hentry (j : Fin n) :
        (U * Matrix.diagonal (fun k => Real.sqrt (lam k)) * Uᵀ) i j =
        ∑ k : Fin n, Real.sqrt (lam k) * U i k * U j k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    simp_rw [hentry]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    rcases hcol_ortho k with hl | hu
    · simp [hl]
    · rw [hu, mul_zero]
  · -- Prove `(B₁ * B₁ᵀ)` has zero row sums directly from `X *ᵥ 1 = 0`.
    intro i
    have hBT1 : ∀ k : Fin n, ∑ j : Fin n, B₁ j k = 0 := by
      intro k
      have hentry (j : Fin n) :
          B₁ j k = (∑ r : Fin n, X r j * U r k) *
            (if lam k = 0 then 0 else 1 / Real.sqrt (Real.sqrt (lam k))) := by
        dsimp only [B₁, D2]
        rw [Matrix.mul_diagonal, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
      simp_rw [hentry, ← Finset.sum_mul]
      have hsum0 : ∑ j : Fin n, ∑ r : Fin n, X r j * U r k = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← Finset.sum_mul, hrow r, zero_mul]
      rw [hsum0, zero_mul]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hBT1, mul_zero, Finset.sum_const_zero]
  · -- `tr(A₁ * A₁ᵀ) = schatten1Norm X`.
    have hAAT : A₁ * A₁ᵀ = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
      have hD1sq : D1 * D1 = Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
      calc A₁ * A₁ᵀ = U * (D1 * D1) * Uᵀ := by
            simp only [A₁, Matrix.transpose_mul, hD1T, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by rw [hD1sq]
    rw [hAAT, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  · -- `tr(B₁ * B₁ᵀ) = tr(B₁ᵀ * B₁) = schatten1Norm X`.
    rw [Matrix.trace_mul_comm]
    have hBTB : B₁ᵀ * B₁ = Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
      calc B₁ᵀ * B₁
          = D2 * (Uᵀ * (X * Xᵀ) * U) * D2 := by
              simp only [B₁, Matrix.transpose_mul, Matrix.transpose_transpose,
                hD2T, Matrix.mul_assoc]
        _ = D2 * ((Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U)) * D2 := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = D2 * Matrix.diagonal lam * D2 := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun i => Real.sqrt (lam i)) := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; ext i
              by_cases hi : lam i = 0
              · simp [hi]
              · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
                have hsq1 : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
                have hsq2 : Real.sqrt (Real.sqrt (lam i)) ≠ 0 :=
                  (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
                simp only [hi, ↓reduceIte]
                have hmul1 : Real.sqrt (Real.sqrt (lam i)) * Real.sqrt (Real.sqrt (lam i)) =
                    Real.sqrt (lam i) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
                have hmul2 : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
                  Real.mul_self_sqrt (hlam_nn i)
                field_simp [hsq2]
                rw [sq, hmul1, hmul2]
    rw [hBTB, Matrix.trace_diagonal]
    rfl

/-- Lemma L10(2): Dimension-independent Schatten-1 tail bound:
`c_{n,k} * |T_k(X)| ≤ e * √k * (e * ‖X‖_{S_1})^k`. -/
theorem tail_bound_schatten1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    c_nk n k * |T_k X k| ≤
      Real.exp 1 * Real.sqrt (k : ℝ) * (Real.exp 1 * schatten1Norm X) ^ k := by
  obtain ⟨A₁, B₁, hAB, hArow, hBrow, hAtr, hBtr⟩ := exists_svd_split_zeroSum hrow hcol
  have hCS : (T_k X k) ^ 2 ≤ T_k (A₁ * A₁ᵀ) k * T_k (B₁ * B₁ᵀ) k := by
    rw [hAB]; exact T_k_mul_transpose_sq_le k A₁ B₁
  have hLA := (T_k_posSemidef_zeroSum_le hk1 hkn (posSemidef_mul_transpose_self A₁) hArow).2
  have hLB := (T_k_posSemidef_zeroSum_le hk1 hkn (posSemidef_mul_transpose_self B₁) hBrow).2
  rw [hAtr] at hLA
  rw [hBtr] at hLB
  have hT_le : |T_k X k| ≤ Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k := by
    have hsq : |T_k X k| ^ 2 ≤ (Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k) ^ 2 := by
      rw [sq_abs]
      calc (T_k X k) ^ 2 ≤ T_k (A₁ * A₁ᵀ) k * T_k (B₁ * B₁ᵀ) k := hCS
        _ ≤ (Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k) *
            (Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k) :=
            mul_le_mul hLA hLB (T_k_mul_transpose_self_nonneg k B₁)
              (mul_nonneg (by positivity) (pow_nonneg (schatten1Norm_nonneg X) k))
        _ = (Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k) ^ 2 := (sq _).symm
    have hnn : 0 ≤ Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k :=
      mul_nonneg (by positivity) (pow_nonneg (schatten1Norm_nonneg X) k)
    nlinarith [abs_nonneg (T_k X k)]
  have hc := c_nk_bounds hk1 hkn
  calc c_nk n k * |T_k X k|
      ≤ (Real.exp 1) ^ k * (Real.exp 1 * Real.sqrt (k : ℝ) * (schatten1Norm X) ^ k) :=
        mul_le_mul hc.2 hT_le (abs_nonneg _) (by positivity)
    _ = Real.exp 1 * Real.sqrt (k : ℝ) * (Real.exp 1 * schatten1Norm X) ^ k := by
        rw [mul_pow]; ring

/-! ## Section 3: Theorem T5 — Quantitative All-`n` Neighborhood Around `J_n` -/

/-- Common upper bound on `Φ(A * Aᵀ) - 1` for `n ≥ 4` and `ρ ≤ 1 / 17`. -/
lemma Phi_mul_transpose_sub_one_le {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (hρ : Real.sqrt (frobNormSq (A - J_mat n)) ≤ 1 / 17) :
    let ρ := Real.sqrt (frobNormSq (A - J_mat n))
    Phi (A * Aᵀ) - 1 ≤ (2 / 3 : ℝ) * ρ ^ 4 + 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 := by
  intro ρ
  have hn_pos : 0 < n := by omega
  set X := A - J_mat n
  set Y := X * Xᵀ
  have hXrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0 := hA.sub_J_mat_row_sum hn_pos
  have hXcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0 := hA.sub_J_mat_col_sum hn_pos
  have hYrow : ∀ i : Fin n, ∑ j : Fin n, Y i j = 0 := by
    intro i
    simp_rw [Y, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hXcol, mul_zero, Finset.sum_const_zero]
  have hYcol : ∀ j : Fin n, ∑ i : Fin n, Y i j = 0 := by
    intro j
    simp_rw [Y, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hXcol, zero_mul, Finset.sum_const_zero]
  have hAAT : A * Aᵀ = J_mat n + Y := by
    have hAeq : A = J_mat n + X := by ext i j; simp [X]
    have hJX : J_mat n * Xᵀ = 0 := by
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, J_mat_apply, ← Finset.mul_sum, hXrow]
    have hXJ : X * J_mat n = 0 := by
      ext i j; simp [Matrix.mul_apply, J_mat_apply, ← Finset.sum_mul, hXrow]
    rw [hAeq, Matrix.transpose_add, J_mat_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, J_mat_mul_self hn_pos, hJX, hXJ]
    simp [Y]
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = frobNormSq X := Real.sq_sqrt (frobNormSq_nonneg X)
  have htrY : Y.trace = ρ ^ 2 := by rw [← frobNormSq_eq_trace_mul_transpose, hρsq]
  -- Split `Phi (A * Aᵀ) = 1 + c_{n,2} T_2(Y) + ∑_{k=3}^n c_{n,k} T_k(Y)`.
  have hPhi_split :
      Phi (A * Aᵀ) - 1 =
      c_nk n 2 * T_k Y 2 + ∑ j ∈ Finset.range (n - 2), c_nk n (j + 3) * T_k Y (j + 3) := by
    rw [hAAT, Phi_J_mat_add hn_pos Y]
    have hrange : n + 1 = 3 + (n - 2) := by omega
    rw [hrange, Finset.sum_range_add]
    have hfirst3 :
        ∑ k ∈ Finset.range 3, c_nk n k * T_k Y k = 1 + c_nk n 2 * T_k Y 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        c_nk_zero, T_k_zero, T_k_one]
      have hY1 : ∑ i : Fin n, ∑ j : Fin n, Y i j = 0 := Finset.sum_eq_zero fun i _ => hYrow i
      rw [hY1, mul_zero, add_zero, one_mul]
    rw [hfirst3]
    have hshift :
        ∑ j ∈ Finset.range (n - 2), c_nk n (3 + j) * T_k Y (3 + j) =
        ∑ j ∈ Finset.range (n - 2), c_nk n (j + 3) * T_k Y (j + 3) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 3 j]
    linarith
  -- Step 1: Bound `c_{n,2} * T_2(Y) ≤ (2/3) * ρ^4` using `frobNormSq Y = ∑ λ_i^2 ≤ (∑ λ_i)^2 = ρ^4`.
  have hY_frob_le : frobNormSq Y ≤ ρ ^ 4 := by
    have hY_psd := posSemidef_mul_transpose_self X
    let lam := hY_psd.isHermitian.eigenvalues
    let U : Matrix (Fin n) (Fin n) ℝ := hY_psd.isHermitian.eigenvectorUnitary
    have hspec : Y = U * Matrix.diagonal lam * Uᵀ := by
      simpa [Y, U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hY_psd.isHermitian.spectral_theorem
    have hUTU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hY_psd.isHermitian.eigenvectorUnitary
    have hYT : Yᵀ = Y := by simp [Y, Matrix.transpose_mul]
    have hfrob_eigs : frobNormSq Y = ∑ i : Fin n, (lam i) ^ 2 := by
      rw [frobNormSq_eq_trace_mul_transpose, hYT]
      have hYsq : Y * Y = U * Matrix.diagonal (fun i => (lam i) ^ 2) * Uᵀ := by
        calc Y * Y = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by rw [hspec]
          _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
              rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (lam i) ^ 2) * Uᵀ := by
              have hsq : (fun i => lam i * lam i) = fun i => (lam i) ^ 2 :=
                funext fun i => (sq (lam i)).symm
              rw [Matrix.diagonal_mul_diagonal, hsq]
      rw [hYsq, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    have htr_eigs : ∑ i : Fin n, lam i = ρ ^ 2 := by
      rw [← htrY, hspec, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hfrob_eigs, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, ← htr_eigs, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hY_psd.eigenvalues_nonneg i) (hY_psd.eigenvalues_nonneg j))
      (Finset.mem_univ i)
  have hc2_le : c_nk n 2 ≤ 4 / 3 := by
    rw [c_nk_two (by omega)]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hterm2 : c_nk n 2 * T_k Y 2 ≤ (2 / 3 : ℝ) * ρ ^ 4 := by
    rw [T_k_two_zeroSum hn_pos hYrow hYcol]
    have h1 : c_nk n 2 * ((1 / 2 : ℝ) * frobNormSq Y) ≤ (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ρ ^ 4) :=
      mul_le_mul hc2_le (mul_le_mul_of_nonneg_left hY_frob_le (by norm_num))
        (mul_nonneg (by norm_num) (frobNormSq_nonneg Y)) (by norm_num)
    linarith
  -- Step 2: Geometric-series tail bound for `k ≥ 3`.
  have hsqrt_k_le : ∀ j : ℕ, Real.sqrt ((j + 3 : ℕ) : ℝ) ≤ 3 * (4 / 3 : ℝ) ^ j := by
    intro j
    have hlin_le : ((j + 3 : ℕ) : ℝ) ≤ 3 * (4 / 3 : ℝ) ^ j := by
      induction j with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ]
        have hm : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
        have hcast : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith
    have hle_lin : Real.sqrt ((j + 3 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 3 by omega)
      have hsq : (Real.sqrt ((j + 3 : ℕ) : ℝ)) ^ 2 ≤ ((j + 3 : ℕ) : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((j + 3 : ℕ) : ℝ)]
    exact hle_lin.trans hlin_le
  have hq_lt : (4 / 3 : ℝ) * (Real.exp 1 * ρ ^ 2) < 1 / 2 := by
    have he := exp_one_lt_68_div_25
    have hρ2 : ρ ^ 2 ≤ (1 / 17 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_nn hρ 2
    nlinarith [Real.exp_pos 1]
  have htail :
      ∑ j ∈ Finset.range (n - 2), c_nk n (j + 3) * T_k Y (j + 3) ≤
      6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 := by
    set q := (4 / 3 : ℝ) * (Real.exp 1 * ρ ^ 2)
    have hq0 : 0 ≤ q := by positivity
    have hterm_le (j : ℕ) (hj : j ∈ Finset.range (n - 2)) :
        c_nk n (j + 3) * T_k Y (j + 3) ≤ 3 * (Real.exp 1) ^ 4 * ρ ^ 6 * q ^ j := by
      have hjn : j + 3 ≤ n := by have := Finset.mem_range.mp hj; omega
      have hc := (c_nk_bounds (by omega : 1 ≤ j + 3) hjn).2
      have hL7 := (T_k_posSemidef_zeroSum_le (by omega : 1 ≤ j + 3) hjn
        (posSemidef_mul_transpose_self X) hYrow).2
      rw [htrY] at hL7
      calc c_nk n (j + 3) * T_k Y (j + 3)
          ≤ (Real.exp 1) ^ (j + 3) * (Real.exp 1 * Real.sqrt ((j + 3 : ℕ) : ℝ) * (ρ ^ 2) ^ (j + 3)) :=
            mul_le_mul hc hL7 (T_k_mul_transpose_self_nonneg _ X) (by positivity)
        _ ≤ (Real.exp 1) ^ (j + 3) * (Real.exp 1 * (3 * (4 / 3 : ℝ) ^ j) * (ρ ^ 2) ^ (j + 3)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hsqrt_k_le j) (Real.exp_pos 1).le)
                (by positivity)) (by positivity)
        _ = 3 * (Real.exp 1) ^ 4 * ρ ^ 6 * q ^ j := by
            dsimp only [q]
            rw [mul_pow, mul_pow, pow_add, pow_add]
            ring
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum1
    have hgeom := geom_sum_le_inv_one_sub hq0 (by linarith) (n - 2)
    have hinv_le : 1 / (1 - q) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have he4 : (Real.exp 1) ^ 4 ≤ (68 / 25 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_68_div_25.le 4
    calc ∑ j ∈ Finset.range (n - 2), c_nk n (j + 3) * T_k Y (j + 3)
        ≤ 3 * (Real.exp 1) ^ 4 * ρ ^ 6 * ∑ j ∈ Finset.range (n - 2), q ^ j := hsum1
      _ ≤ 3 * (Real.exp 1) ^ 4 * ρ ^ 6 * 2 :=
          mul_le_mul_of_nonneg_left (hgeom.trans hinv_le) (by positivity)
      _ ≤ 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 := by
          have : 0 ≤ ρ ^ 6 := pow_nonneg hρ_nn 6
          nlinarith
  linarith

/-- Helper: strict positivity of `Φ(A)^2 - Φ(A Aᵀ)` implies strict `gyiresSingleTerm A`
and strict `gyiresConj20 A` whenever `Φ(Aᵀ)^2 - Φ(Aᵀ A) > 0`. -/
lemma strict_gyires_of_Phi_gap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hgap : 0 < (Phi A) ^ 2 - Phi (A * Aᵀ)) :
    d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 := by
  unfold Phi at hgap
  have hd := d_n_pos n
  have h1 : (A * Aᵀ).permanent / d_n n < (A.permanent / d_n n) ^ 2 := by linarith
  rw [div_pow, div_lt_div_iff₀ hd (pow_pos hd 2)] at h1
  nlinarith [h1, hd]

/-- Theorem T5(1) (Unconditional All-`n` Frobenius Ball):
For every `n ≥ 4` and every `A ∈ Ω_n` with `0 < ‖A - J_n‖_F ≤ (1 / 10) * n^(-5/12)`,
`Φ(A)^2 - Φ(A * Aᵀ) > (1 / 4) * ‖A - J_n‖_F^2 > 0`, and in particular both single-term
`gyiresSingleTerm A` and `gyiresConj20 A` hold strictly. -/
theorem gyires_neighborhood_frob {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (hpos : 0 < frobNormSq (A - J_mat n))
    (hball : Real.sqrt (frobNormSq (A - J_mat n)) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) :
    (1 / 4 : ℝ) * frobNormSq (A - J_mat n) < (Phi A) ^ 2 - Phi (A * Aᵀ) ∧
      d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set X := A - J_mat n
  set ρ := Real.sqrt (frobNormSq X)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρsq : ρ ^ 2 = frobNormSq X := Real.sq_sqrt (frobNormSq_nonneg X)
  have hXrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0 := hA.sub_J_mat_row_sum hn_pos
  have hXcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0 := hA.sub_J_mat_col_sum hn_pos
  -- Step 1: `ρ < 1 / 17` since `(17/10)^12 < 4^5`.
  have hρ_lt_17 : ρ < 1 / 17 := by
    have h4_le_n : (n : ℝ) ^ (-(5 / 12 : ℝ)) ≤ (4 : ℝ) ^ (-(5 / 12 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hn4R (by norm_num)
    have h4_lt : (4 : ℝ) ^ (-(5 / 12 : ℝ)) < 10 / 17 := by
      have h12 : ((4 : ℝ) ^ (-(5 / 12 : ℝ))) ^ 12 < (10 / 17 : ℝ) ^ 12 := by
        have hrew : ((4 : ℝ) ^ (-(5 / 12 : ℝ))) ^ 12 = (4 : ℝ) ^ (-((5 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [hrew, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 12
      linarith
    calc ρ ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ)) := hball
      _ ≤ (1 / 10 : ℝ) * (4 : ℝ) ^ (-(5 / 12 : ℝ)) := by linarith
      _ < (1 / 10 : ℝ) * (10 / 17 : ℝ) := by linarith
      _ = 1 / 17 := by norm_num
  -- Step 2: `n^(5/4) * ρ^3 ≤ 1 / 1000` and `q := 2 * n^(1/4) * ρ < 1 / 5`.
  have hn54_ρ3 : (n : ℝ) ^ (5 / 4 : ℝ) * ρ ^ 3 ≤ 1 / 1000 := by
    have h1 : ρ ^ 3 ≤ ((1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) ^ 3 :=
      pow_le_pow_left₀ hρ_pos.le hball 3
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hnR.le (5 / 4 : ℝ))
    have hcancel : (n : ℝ) ^ (5 / 4 : ℝ) * ((1 / 10 : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 12 : ℝ) * (3 : ℕ))) =
        1 / 1000 := by
      have : (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ) * (3 : ℕ)) = 1 := by
        rw [← Real.rpow_add hnR]; norm_num
      calc (n : ℝ) ^ (5 / 4 : ℝ) * ((1 / 10 : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 12 : ℝ) * (3 : ℕ)))
          = (1 / 10 : ℝ) ^ 3 * ((n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ) * (3 : ℕ))) := by ring
        _ = 1 / 1000 := by rw [this]; norm_num
    linarith
  set q := 2 * (n : ℝ) ^ (1 / 4 : ℝ) * ρ
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 / 5 := by
    have hle : q ≤ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hball (show 0 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) by positivity)
      have hrew : 2 * (n : ℝ) ^ (1 / 4 : ℝ) * ((1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) =
          (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
        have hadd : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ)) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add hnR]; congr 1; norm_num
        linarith [show 2 * (n : ℝ) ^ (1 / 4 : ℝ) * ((1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) =
          (1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) by ring]
      dsimp only [q]; linarith
    have hn_neg : (n : ℝ) ^ (-(1 / 6 : ℝ)) < 1 := by
      have hgt1 : (1 : ℝ) < (n : ℝ) := by linarith
      exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
    linarith
  -- Step 3: Split `Phi A - 1 = c_{n,2} T_2(X) + c_{n,3} T_3(X) + c_{n,4} T_4(X) + ∑_{k=5}^n c_{n,k} T_k(X)`.
  have hPhiA_split :
      Phi A - 1 =
      c_nk n 2 * T_k X 2 + c_nk n 3 * T_k X 3 + c_nk n 4 * T_k X 4 +
        ∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5) := by
    have hAeq : A = J_mat n + X := by ext i j; simp [X]
    rw [hAeq, Phi_J_mat_add hn_pos X]
    have hrange : n + 1 = 5 + (n - 4) := by omega
    rw [hrange, Finset.sum_range_add]
    have hfirst5 :
        ∑ k ∈ Finset.range 5, c_nk n k * T_k X k =
        1 + c_nk n 2 * T_k X 2 + c_nk n 3 * T_k X 3 + c_nk n 4 * T_k X 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, c_nk_zero, T_k_zero, T_k_one]
      have hX1 : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := Finset.sum_eq_zero fun i _ => hXrow i
      rw [hX1, mul_zero, add_zero, one_mul]
    rw [hfirst5]
    have hshift :
        ∑ j ∈ Finset.range (n - 4), c_nk n (5 + j) * T_k X (5 + j) =
        ∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 5 j]
    linarith
  -- Step 4: Bound `|∑_{k=5}^n c_{n,k} T_k(X)| ≤ (68 / 625) * ρ^2`.
  have hk14_le : ∀ j : ℕ, ((j + 5 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) * (11 / 10 : ℝ) ^ j := by
    intro j
    have h4 : ((j + 5 : ℕ) : ℝ) ≤ ((3 / 2 : ℝ) * (11 / 10 : ℝ) ^ j) ^ 4 := by
      induction j with
      | zero => norm_num
      | succ m ih =>
        have hstep : ((m + 1 + 5 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) := by
          have hm : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m + 5 by omega)
          have hcast : ((m + 1 + 5 : ℕ) : ℝ) = ((m + 5 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; linarith
        have h11 : (6 / 5 : ℝ) ≤ (11 / 10 : ℝ) ^ 4 := by norm_num
        calc ((m + 1 + 5 : ℕ) : ℝ)
            ≤ (6 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) := hstep
          _ ≤ (11 / 10 : ℝ) ^ 4 * ((3 / 2 : ℝ) * (11 / 10 : ℝ) ^ m) ^ 4 :=
              mul_le_mul h11 ih (by positivity) (by positivity)
          _ = ((3 / 2 : ℝ) * (11 / 10 : ℝ) ^ (m + 1)) ^ 4 := by rw [pow_succ]; ring
    have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) * _), ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hR5_le :
      |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)| ≤ (68 / 625 : ℝ) * ρ ^ 2 := by
    set r := (11 / 10 : ℝ) * q
    have hr0 : 0 ≤ r := by positivity
    have hr_lt : r < 11 / 50 := by dsimp only [r]; linarith
    have hterm_le (j : ℕ) (hj : j ∈ Finset.range (n - 4)) :
        |c_nk n (j + 5) * T_k X (j + 5)| ≤ (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * r ^ j := by
      have hjn : j + 5 ≤ n := by have := Finset.mem_range.mp hj; omega
      have hc_nn : 0 ≤ c_nk n (j + 5) := by unfold c_nk; positivity
      rw [abs_mul, abs_of_nonneg hc_nn]
      have hL10 := tail_bound_frob_ge5 (by omega : 5 ≤ j + 5) hjn hXrow hXcol
      have hsq_e := sqrt_exp_one_lt
      calc c_nk n (j + 5) * |T_k X (j + 5)|
          ≤ Real.sqrt (Real.exp 1) * (((j + 5 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * q ^ (j + 5) := hL10
        _ ≤ (17 / 10 : ℝ) * ((3 / 2 : ℝ) * (11 / 10 : ℝ) ^ j) * q ^ (j + 5) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hsq_e.le (hk14_le j) (by positivity) (by norm_num)) (by positivity)
        _ = (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * r ^ j := by
            dsimp only [r, q]; simp only [mul_pow, pow_add]; ring
    have hsum_abs :
        |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)| ≤
        (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * ∑ j ∈ Finset.range (n - 4), r ^ j := by
      calc |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)|
          ≤ ∑ j ∈ Finset.range (n - 4), |c_nk n (j + 5) * T_k X (j + 5)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n - 4), (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * r ^ j :=
            Finset.sum_le_sum hterm_le
        _ = (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * ∑ j ∈ Finset.range (n - 4), r ^ j :=
            (Finset.mul_sum _ _ _).symm
    have hgeom : ∑ j ∈ Finset.range (n - 4), r ^ j ≤ 4 / 3 := by
      have h1 := geom_sum_le_inv_one_sub hr0 (by linarith) (n - 4)
      have h2 : 1 / (1 - r) ≤ 4 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact h1.trans h2
    have hq5 : q ^ 5 = 32 * ((n : ℝ) ^ (5 / 4 : ℝ) * ρ ^ 3) * ρ ^ 2 := by
      dsimp only [q]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
      have hexp : (1 / 4 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 4 := by norm_num
      rw [hexp]; ring
    calc |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)|
        ≤ (17 / 10 : ℝ) * (3 / 2 : ℝ) * q ^ 5 * (4 / 3 : ℝ) :=
          hsum_abs.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = (544 / 5 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ) * ρ ^ 3) * ρ ^ 2 := by rw [hq5]; ring
      _ ≤ (544 / 5 : ℝ) * (1 / 1000 : ℝ) * ρ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn54_ρ3 (by norm_num))
            (sq_nonneg ρ)
      _ = (68 / 625 : ℝ) * ρ ^ 2 := by ring
  -- Step 5: Bound `c_{n,2} ≥ 1`, `c_{n,3} ≤ 8/3`, `c_{n,4} ≤ 32/3` and combine.
  have hc2_ge : 1 ≤ c_nk n 2 := (c_nk_bounds (by norm_num) (by omega)).1
  have hc3_le : c_nk n 3 ≤ 8 / 3 := by
    rw [c_nk_three (by omega)]
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hc4_le : c_nk n 4 ≤ 32 / 3 := by
    rw [c_nk_four (by omega)]
    rw [div_le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)]
    have hdiff : 32 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) - 3 * (n : ℝ) ^ 3 =
        ((n : ℝ) - 4) * (29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48) := by ring
    have h1 : 0 ≤ 29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48 := by nlinarith
    have h2 : 0 ≤ ((n : ℝ) - 4) * (29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48) :=
      mul_nonneg (by linarith) h1
    linarith
  have hT2 : (1 / 2 : ℝ) * ρ ^ 2 ≤ c_nk n 2 * T_k X 2 := by
    rw [T_k_two_zeroSum hn_pos hXrow hXcol, ← hρsq]
    nlinarith [sq_nonneg ρ]
  have hT3 : -(16 / 153 : ℝ) * ρ ^ 2 ≤ c_nk n 3 * T_k X 3 := by
    have habs := abs_T_k_three_le hn_pos hXrow hXcol
    have hc3_nn : 0 ≤ c_nk n 3 := by unfold c_nk; positivity
    have h1 : |c_nk n 3 * T_k X 3| ≤ (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) := by
      rw [abs_mul, abs_of_nonneg hc3_nn]
      exact mul_le_mul hc3_le habs (abs_nonneg _) (by norm_num)
    have h2 : (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) ≤ (16 / 153 : ℝ) * ρ ^ 2 := by
      have : (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) = (16 / 9 : ℝ) * ρ * ρ ^ 2 := by ring
      rw [this]
      have hρ17 : (16 / 9 : ℝ) * ρ ≤ 16 / 153 := by linarith
      nlinarith [sq_nonneg ρ]
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hT4 : -(16 / 289 : ℝ) * ρ ^ 2 ≤ c_nk n 4 * T_k X 4 := by
    have hge := T_k_four_ge hn_pos hXrow hXcol
    rw [← hρsq] at hge
    have hc4_nn : 0 ≤ c_nk n 4 := by unfold c_nk; positivity
    have h1 : c_nk n 4 * (-(3 / 2 : ℝ) * (ρ ^ 2) ^ 2) ≤ c_nk n 4 * T_k X 4 :=
      mul_le_mul_of_nonneg_left hge hc4_nn
    have hρ2_le : ρ ^ 2 ≤ 1 / 289 := by
      have := pow_le_pow_left₀ hρ_pos.le hρ_lt_17.le 2; norm_num at this; exact this
    have h2 : -(16 / 289 : ℝ) * ρ ^ 2 ≤ c_nk n 4 * (-(3 / 2 : ℝ) * (ρ ^ 2) ^ 2) := by
      have hle_pos : c_nk n 4 * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2) ≤ (16 / 289 : ℝ) * ρ ^ 2 := by
        calc c_nk n 4 * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2)
            ≤ (32 / 3 : ℝ) * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hc4_le (by positivity)
          _ = 16 * ρ ^ 2 * ρ ^ 2 := by ring
          _ ≤ 16 * (1 / 289 : ℝ) * ρ ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
          _ = (16 / 289 : ℝ) * ρ ^ 2 := by ring
      linarith
    linarith
  have hDelta : (751889 / 3251250 : ℝ) * ρ ^ 2 ≤ Phi A - 1 := by
    have hR5_lb := (abs_le.mp hR5_le).1
    linarith
  have hAAT_ub := Phi_mul_transpose_sub_one_le hn hA hρ_lt_17.le
  have hAAT_ub' :
      Phi (A * Aᵀ) - 1 ≤ ((2 / 867 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4) * ρ ^ 2 := by
    have hρ2 : ρ ^ 2 ≤ (1 / 17 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_lt_17.le 2
    have hρ4 : ρ ^ 4 ≤ (1 / 17 : ℝ) ^ 4 := pow_le_pow_left₀ hρ_pos.le hρ_lt_17.le 4
    have h1 : (2 / 3 : ℝ) * ρ ^ 4 ≤ (2 / 867 : ℝ) * ρ ^ 2 := by
      calc (2 / 3 : ℝ) * ρ ^ 4 = ((2 / 3 : ℝ) * ρ ^ 2) * ρ ^ 2 := by ring
        _ ≤ ((2 / 3 : ℝ) * (1 / 17 : ℝ) ^ 2) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
        _ = (2 / 867 : ℝ) * ρ ^ 2 := by ring
    have h2 : 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 ≤ 6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4 * ρ ^ 2 := by
      calc 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 = (6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 4) * ρ ^ 2 := by ring
        _ ≤ (6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ4 (by positivity)) (sq_nonneg ρ)
        _ = 6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4 * ρ ^ 2 := by ring
    linarith
  have hPhi_gap : (1 / 4 : ℝ) * ρ ^ 2 < (Phi A) ^ 2 - Phi (A * Aᵀ) := by
    have hsq_id : (Phi A) ^ 2 - 1 = 2 * (Phi A - 1) + (Phi A - 1) ^ 2 := by ring
    have hmargin : (1 / 4 : ℝ) <
        2 * (751889 / 3251250 : ℝ) - ((2 / 867 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4) := by
      norm_num
    have hρ2_pos : 0 < ρ ^ 2 := pow_pos hρ_pos 2
    have hstep1 : 2 * (751889 / 3251250 : ℝ) * ρ ^ 2 -
        ((2 / 867 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 17 : ℝ) ^ 4) * ρ ^ 2 ≤
        (Phi A) ^ 2 - Phi (A * Aᵀ) := by
      linarith only [sq_nonneg (Phi A - 1), hsq_id, hDelta, hAAT_ub']
    have hmul := mul_lt_mul_of_pos_right hmargin hρ2_pos
    rw [sub_mul] at hmul
    linarith only [hstep1, hmul]
  rw [hρsq] at hPhi_gap
  exact ⟨hPhi_gap, strict_gyires_of_Phi_gap (lt_trans (by positivity) hPhi_gap)⟩

/-- Theorem T5(2) (Dimension-Independent Schatten-1 Ball):
For every `n ≥ 4` and `A ∈ Ω_n` with `0 < ρ ≤ 1 / 20` and `‖A - J_n‖_{S_1} ≤ (1 / 10) * ρ^(2/5)`,
`Φ(A)^2 - Φ(A * Aᵀ) > (1 / 2) * ρ^2 > 0`, and in particular strict `gyiresSingleTerm A` holds. -/
theorem gyires_neighborhood_schatten1 {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (hpos : 0 < frobNormSq (A - J_mat n))
    (hρ20 : Real.sqrt (frobNormSq (A - J_mat n)) ≤ 1 / 20)
    (hs1 : schatten1Norm (A - J_mat n) ≤
      (1 / 10 : ℝ) * (Real.sqrt (frobNormSq (A - J_mat n))) ^ (2 / 5 : ℝ)) :
    (1 / 2 : ℝ) * frobNormSq (A - J_mat n) < (Phi A) ^ 2 - Phi (A * Aᵀ) ∧
      d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 ∧
      d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) <
        4 * A.permanent ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set X := A - J_mat n
  set ρ := Real.sqrt (frobNormSq X)
  set s1 := schatten1Norm X
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρsq : ρ ^ 2 = frobNormSq X := Real.sq_sqrt (frobNormSq_nonneg X)
  have hs1_nn : 0 ≤ s1 := schatten1Norm_nonneg X
  have hXrow : ∀ i : Fin n, ∑ j : Fin n, X i j = 0 := hA.sub_J_mat_row_sum hn_pos
  have hXcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0 := hA.sub_J_mat_col_sum hn_pos
  -- Step 1: `s1^5 ≤ 10^(-5) * ρ^2` and `s1 < 1 / 30`.
  have hs1_pow5 : s1 ^ 5 ≤ (1 / 100000 : ℝ) * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ hs1_nn hs1 5
    rw [mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ_pos.le] at h1
    have hexp : (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at h1
    norm_num at h1; exact h1
  have hs1_lt_30 : s1 < 1 / 30 := by
    have h5 : s1 ^ 5 < (1 / 30 : ℝ) ^ 5 := by
      have hρ2 : ρ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ20 2
      calc s1 ^ 5 ≤ (1 / 100000 : ℝ) * ρ ^ 2 := hs1_pow5
        _ ≤ (1 / 100000 : ℝ) * (1 / 20 : ℝ) ^ 2 := by linarith
        _ < (1 / 30 : ℝ) ^ 5 := by norm_num
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  -- Step 2: Split `Phi A - 1` and bound tail `R5` via `tail_bound_schatten1`.
  have hPhiA_split :
      Phi A - 1 =
      c_nk n 2 * T_k X 2 + c_nk n 3 * T_k X 3 + c_nk n 4 * T_k X 4 +
        ∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5) := by
    have hAeq : A = J_mat n + X := by ext i j; simp [X]
    rw [hAeq, Phi_J_mat_add hn_pos X]
    have hrange : n + 1 = 5 + (n - 4) := by omega
    rw [hrange, Finset.sum_range_add]
    have hfirst5 :
        ∑ k ∈ Finset.range 5, c_nk n k * T_k X k =
        1 + c_nk n 2 * T_k X 2 + c_nk n 3 * T_k X 3 + c_nk n 4 * T_k X 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, c_nk_zero, T_k_zero, T_k_one]
      have hX1 : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := Finset.sum_eq_zero fun i _ => hXrow i
      rw [hX1, mul_zero, add_zero, one_mul]
    rw [hfirst5]
    have hshift :
        ∑ j ∈ Finset.range (n - 4), c_nk n (5 + j) * T_k X (5 + j) =
        ∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 5 j]
    linarith
  have hsqrt_le : ∀ j : ℕ, Real.sqrt ((j + 5 : ℕ) : ℝ) ≤ 3 * (6 / 5 : ℝ) ^ j := by
    intro j
    have hsq : ((j + 5 : ℕ) : ℝ) ≤ (3 * (6 / 5 : ℝ) ^ j) ^ 2 := by
      induction j with
      | zero => norm_num
      | succ m ih =>
        have hstep : ((m + 1 + 5 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) := by
          have hm : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m + 5 by omega)
          have hcast : ((m + 1 + 5 : ℕ) : ℝ) = ((m + 5 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; linarith
        have h65 : (6 / 5 : ℝ) ≤ (6 / 5 : ℝ) ^ 2 := by norm_num
        calc ((m + 1 + 5 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) := hstep
          _ ≤ (6 / 5 : ℝ) ^ 2 * (3 * (6 / 5 : ℝ) ^ m) ^ 2 :=
              mul_le_mul h65 ih (by positivity) (by positivity)
          _ = (3 * (6 / 5 : ℝ) ^ (m + 1)) ^ 2 := by rw [pow_succ]; ring
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hR5_le :
      |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)| ≤
      (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ) * ρ ^ 2 := by
    set r := (6 / 5 : ℝ) * (Real.exp 1 * s1)
    have hr0 : 0 ≤ r := by positivity
    have hr_lt : r < 1 / 5 := by
      dsimp only [r]
      have he := exp_one_lt_68_div_25
      have hmul : Real.exp 1 * s1 < (68 / 25 : ℝ) * (1 / 30 : ℝ) := by
        have h1 : Real.exp 1 * s1 ≤ (68 / 25 : ℝ) * s1 := mul_le_mul_of_nonneg_right he.le hs1_nn
        linarith
      linarith
    have hterm_le (j : ℕ) (hj : j ∈ Finset.range (n - 4)) :
        |c_nk n (j + 5) * T_k X (j + 5)| ≤ 3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * r ^ j := by
      have hjn : j + 5 ≤ n := by have := Finset.mem_range.mp hj; omega
      have hc_nn : 0 ≤ c_nk n (j + 5) := by unfold c_nk; positivity
      rw [abs_mul, abs_of_nonneg hc_nn]
      have hL10 := tail_bound_schatten1 (by omega : 1 ≤ j + 5) hjn hXrow hXcol
      calc c_nk n (j + 5) * |T_k X (j + 5)|
          ≤ Real.exp 1 * Real.sqrt ((j + 5 : ℕ) : ℝ) * (Real.exp 1 * s1) ^ (j + 5) := hL10
        _ ≤ Real.exp 1 * (3 * (6 / 5 : ℝ) ^ j) * (Real.exp 1 * s1) ^ (j + 5) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsqrt_le j) (Real.exp_pos 1).le) (by positivity)
        _ = 3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * r ^ j := by
            dsimp only [r]; rw [mul_pow, pow_add]; ring
    have hsum_abs :
        |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)| ≤
        3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * ∑ j ∈ Finset.range (n - 4), r ^ j := by
      calc |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)|
          ≤ ∑ j ∈ Finset.range (n - 4), |c_nk n (j + 5) * T_k X (j + 5)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n - 4), 3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * r ^ j :=
            Finset.sum_le_sum hterm_le
        _ = 3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * ∑ j ∈ Finset.range (n - 4), r ^ j :=
            (Finset.mul_sum _ _ _).symm
    have hgeom : ∑ j ∈ Finset.range (n - 4), r ^ j ≤ 5 / 4 := by
      have h1 := geom_sum_le_inv_one_sub hr0 (by linarith) (n - 4)
      have h2 : 1 / (1 - r) ≤ 5 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact h1.trans h2
    have he6 : (Real.exp 1) ^ 6 ≤ (68 / 25 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_68_div_25.le 6
    calc |∑ j ∈ Finset.range (n - 4), c_nk n (j + 5) * T_k X (j + 5)|
        ≤ 3 * Real.exp 1 * (Real.exp 1 * s1) ^ 5 * (5 / 4 : ℝ) :=
          hsum_abs.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = (15 / 4 : ℝ) * (Real.exp 1) ^ 6 * s1 ^ 5 := by rw [mul_pow]; ring
      _ ≤ (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * ((1 / 100000 : ℝ) * ρ ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left he6 (by norm_num)) hs1_pow5
            (pow_nonneg hs1_nn 5) (by positivity)
      _ = (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ) * ρ ^ 2 := by ring
  -- Step 3: Combine `T_2, T_3, T_4, R_5` and `Φ(A * Aᵀ) - 1` at `ρ ≤ 1 / 20`.
  have hc2_ge : 1 ≤ c_nk n 2 := (c_nk_bounds (by norm_num) (by omega)).1
  have hc3_le : c_nk n 3 ≤ 8 / 3 := by
    rw [c_nk_three (by omega), div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  have hc4_le : c_nk n 4 ≤ 32 / 3 := by
    rw [c_nk_four (by omega),
      div_le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)]
    have hdiff : 32 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) - 3 * (n : ℝ) ^ 3 =
        ((n : ℝ) - 4) * (29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48) := by ring
    have h1 : 0 ≤ 29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48 := by nlinarith
    have h2 : 0 ≤ ((n : ℝ) - 4) * (29 * (n : ℝ) ^ 2 - 76 * (n : ℝ) + 48) :=
      mul_nonneg (by linarith) h1
    linarith
  have hT2 : (1 / 2 : ℝ) * ρ ^ 2 ≤ c_nk n 2 * T_k X 2 := by
    rw [T_k_two_zeroSum hn_pos hXrow hXcol, ← hρsq]; nlinarith [sq_nonneg ρ]
  have hT3 : -(4 / 45 : ℝ) * ρ ^ 2 ≤ c_nk n 3 * T_k X 3 := by
    have habs := abs_T_k_three_le hn_pos hXrow hXcol
    have hc3_nn : 0 ≤ c_nk n 3 := by unfold c_nk; positivity
    have h1 : |c_nk n 3 * T_k X 3| ≤ (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) := by
      rw [abs_mul, abs_of_nonneg hc3_nn]
      exact mul_le_mul hc3_le habs (abs_nonneg _) (by norm_num)
    have h2 : (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) ≤ (4 / 45 : ℝ) * ρ ^ 2 := by
      have : (8 / 3 : ℝ) * ((2 / 3 : ℝ) * ρ ^ 3) = (16 / 9 : ℝ) * ρ * ρ ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg ρ]
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hT4 : -(1 / 25 : ℝ) * ρ ^ 2 ≤ c_nk n 4 * T_k X 4 := by
    have hge := T_k_four_ge hn_pos hXrow hXcol
    rw [← hρsq] at hge
    have hc4_nn : 0 ≤ c_nk n 4 := by unfold c_nk; positivity
    have h1 := mul_le_mul_of_nonneg_left hge hc4_nn
    have hρ2_le : ρ ^ 2 ≤ 1 / 400 := by
      have := pow_le_pow_left₀ hρ_pos.le hρ20 2; norm_num at this; exact this
    have hle_pos : c_nk n 4 * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2) ≤ (1 / 25 : ℝ) * ρ ^ 2 := by
      calc c_nk n 4 * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2)
          ≤ (32 / 3 : ℝ) * ((3 / 2 : ℝ) * (ρ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_right hc4_le (by positivity)
        _ = 16 * ρ ^ 2 * ρ ^ 2 := by ring
        _ ≤ 16 * (1 / 400 : ℝ) * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
        _ = (1 / 25 : ℝ) * ρ ^ 2 := by ring
    linarith
  have hDelta :
      ((1 / 2 : ℝ) - 4 / 45 - 1 / 25 - (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ)) * ρ ^ 2 ≤
      Phi A - 1 := by
    have hR5_lb := (abs_le.mp hR5_le).1
    linarith
  have hAAT_ub := Phi_mul_transpose_sub_one_le hn hA (by linarith : ρ ≤ 1 / 17)
  have hAAT_ub' :
      Phi (A * Aᵀ) - 1 ≤ ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) * ρ ^ 2 := by
    have hρ2 : ρ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ20 2
    have hρ4 : ρ ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ hρ_pos.le hρ20 4
    have h1 : (2 / 3 : ℝ) * ρ ^ 4 ≤ (2 / 1200 : ℝ) * ρ ^ 2 := by
      calc (2 / 3 : ℝ) * ρ ^ 4 = ((2 / 3 : ℝ) * ρ ^ 2) * ρ ^ 2 := by ring
        _ ≤ ((2 / 3 : ℝ) * (1 / 20 : ℝ) ^ 2) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
        _ = (2 / 1200 : ℝ) * ρ ^ 2 := by ring
    have h2 : 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 ≤ 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4 * ρ ^ 2 := by
      calc 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 = (6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 4) * ρ ^ 2 := by ring
        _ ≤ (6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ4 (by positivity)) (sq_nonneg ρ)
        _ = 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4 * ρ ^ 2 := by ring
    linarith
  have hPhi_gap : (1 / 2 : ℝ) * ρ ^ 2 < (Phi A) ^ 2 - Phi (A * Aᵀ) := by
    have hsq_id : (Phi A) ^ 2 - 1 = 2 * (Phi A - 1) + (Phi A - 1) ^ 2 := by ring
    have hmargin : (1 / 2 : ℝ) <
        2 * ((1 / 2 : ℝ) - 4 / 45 - 1 / 25 - (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ)) -
        ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) := by norm_num
    have hρ2_pos : 0 < ρ ^ 2 := pow_pos hρ_pos 2
    have hstep1 :
        (2 * ((1 / 2 : ℝ) - 4 / 45 - 1 / 25 - (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ)) -
          ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4)) * ρ ^ 2 ≤
        (Phi A) ^ 2 - Phi (A * Aᵀ) := by
      linarith only [sq_nonneg (Phi A - 1), hsq_id, hDelta, hAAT_ub']
    have hmul := mul_lt_mul_of_pos_right hmargin hρ2_pos
    linarith only [hstep1, hmul]
  rw [hρsq] at hPhi_gap
  have hATA_gap : (1 / 2 : ℝ) * frobNormSq X < (Phi Aᵀ) ^ 2 - Phi (Aᵀ * (Aᵀ)ᵀ) := by
    have hX_T : frobNormSq (Aᵀ - J_mat n) = frobNormSq X := by
      rw [← J_mat_transpose n, ← Matrix.transpose_sub, frobNormSq_transpose]
    have hATA_ub := Phi_mul_transpose_sub_one_le hn hA.transpose (by rw [hX_T]; linarith)
    rw [hX_T] at hATA_ub
    have hATA_ub' :
        Phi (Aᵀ * (Aᵀ)ᵀ) - 1 ≤ ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) * ρ ^ 2 := by
      have hρ2 : ρ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ20 2
      have hρ4 : ρ ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ hρ_pos.le hρ20 4
      have h1 : (2 / 3 : ℝ) * ρ ^ 4 ≤ (2 / 1200 : ℝ) * ρ ^ 2 := by
        calc (2 / 3 : ℝ) * ρ ^ 4 = ((2 / 3 : ℝ) * ρ ^ 2) * ρ ^ 2 := by ring
          _ ≤ ((2 / 3 : ℝ) * (1 / 20 : ℝ) ^ 2) * ρ ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
          _ = (2 / 1200 : ℝ) * ρ ^ 2 := by ring
      have h2 : 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 ≤ 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4 * ρ ^ 2 := by
        calc 6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 6 = (6 * (68 / 25 : ℝ) ^ 4 * ρ ^ 4) * ρ ^ 2 := by ring
          _ ≤ (6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) * ρ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ4 (by positivity)) (sq_nonneg ρ)
          _ = 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4 * ρ ^ 2 := by ring
      linarith
    have hsq_id : (Phi A) ^ 2 - 1 = 2 * (Phi A - 1) + (Phi A - 1) ^ 2 := by ring
    have hmargin : (1 / 2 : ℝ) <
        2 * ((1 / 2 : ℝ) - 4 / 45 - 1 / 25 - (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ)) -
        ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4) := by norm_num
    have hρ2_pos : 0 < ρ ^ 2 := pow_pos hρ_pos 2
    have hstep1 :
        (2 * ((1 / 2 : ℝ) - 4 / 45 - 1 / 25 - (15 / 4 : ℝ) * (68 / 25 : ℝ) ^ 6 * (1 / 100000 : ℝ)) -
          ((2 / 1200 : ℝ) + 6 * (68 / 25 : ℝ) ^ 4 * (1 / 20 : ℝ) ^ 4)) * ρ ^ 2 ≤
        (Phi A) ^ 2 - Phi (Aᵀ * (Aᵀ)ᵀ) := by
      linarith only [sq_nonneg (Phi A - 1), hsq_id, hDelta, hATA_ub']
    have hmul := mul_lt_mul_of_pos_right hmargin hρ2_pos
    rw [Phi_transpose, ← hρsq]
    linarith only [hstep1, hmul]
  have hsingleA := strict_gyires_of_Phi_gap (lt_trans (by positivity) hPhi_gap)
  have hsingleAT := strict_gyires_of_Phi_gap (lt_trans (by positivity) hATA_gap)
  exact ⟨hPhi_gap, hsingleA, gyiresConj20_strict_of_singleTerm hsingleA hsingleAT.le⟩

/-- Theorem T5(2) Low-Rank Corollary (Dimension-Independent):
For every `n ≥ 4`, `r ≥ 1`, and `A ∈ Ω_n` with `A.rank ≤ r + 1` and
`0 < ‖A - J_n‖_F ≤ (1 / 50) * r^(-5/6)`, strict `gyiresSingleTerm A` holds independently of `n`. -/
theorem gyires_neighborhood_lowRank {n r : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (hrank : A.rank ≤ r + 1)
    (hpos : 0 < frobNormSq (A - J_mat n))
    (hball : Real.sqrt (frobNormSq (A - J_mat n)) ≤ (1 / 50 : ℝ) * (r : ℝ) ^ (-(5 / 6 : ℝ))) :
    (1 / 2 : ℝ) * frobNormSq (A - J_mat n) < (Phi A) ^ 2 - Phi (A * Aᵀ) ∧
      d_n n * (A * Aᵀ).permanent < A.permanent ^ 2 ∧
      d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) <
        4 * A.permanent ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set X := A - J_mat n
  set ρ := Real.sqrt (frobNormSq X)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρsq : ρ ^ 2 = frobNormSq X := Real.sq_sqrt (frobNormSq_nonneg X)
  -- Step 1: `X.rank ≤ r` since `range X < range A` strictly (`1 ∈ range A`, `1 ∉ range X`).
  have hX_rank : X.rank ≤ r := by
    have hX_eq : X = A * ((1 : Matrix (Fin n) (Fin n) ℝ) - J_mat n) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hA.mul_J_mat]
    have hle_sub : LinearMap.range X.mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rw [hX_eq, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    have hones_in_A : (fun _ : Fin n => (1 : ℝ)) ∈ LinearMap.range A.mulVecLin := by
      refine ⟨fun _ => 1, ?_⟩
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hA.row_sum i
    have hones_notin_X : (fun _ : Fin n => (1 : ℝ)) ∉ LinearMap.range X.mulVecLin := by
      rintro ⟨v, hv⟩
      have hsum_v : ∑ i : Fin n, (X.mulVecLin v) i = 0 := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, hA.sub_J_mat_col_sum hn_pos j, zero_mul]
      have hsum_1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
      rw [hv] at hsum_v
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      exact hn0 (hsum_1.symm.trans hsum_v)
    have hlt_sub : LinearMap.range X.mulVecLin < LinearMap.range A.mulVecLin :=
      lt_of_le_of_ne hle_sub fun h => hones_notin_X (h ▸ hones_in_A)
    have hlt_rank : X.rank < A.rank := Submodule.finrank_lt_finrank_of_lt hlt_sub
    omega
  -- Step 2: `‖X‖_{S_1} ≤ √r * ρ` via Cauchy–Schwarz on the `≤ r` nonzero eigenvalues of `X Xᵀ`.
  have hH_rank : (X * Xᵀ).rank ≤ r := by
    have h1 : (X * Xᵀ).rank ≤ X.rank := Matrix.rank_mul_le_left X Xᵀ
    exact h1.trans hX_rank
  have hs1_le : schatten1Norm X ≤ Real.sqrt (r : ℝ) * ρ := by
    classical
    have hH_psd := posSemidef_mul_transpose_self X
    let lam := hH_psd.isHermitian.eigenvalues
    let nz : Finset (Fin n) := Finset.univ.filter fun i => lam i ≠ 0
    have hnz_card : nz.card ≤ r := by
      have hcard_eq : (X * Xᵀ).rank = Fintype.card {i : Fin n // lam i ≠ 0} :=
        hH_psd.isHermitian.rank_eq_card_non_zero_eigs
      rw [← Fintype.card_subtype (fun i : Fin n => lam i ≠ 0)]
      omega
    have hs1_eq : schatten1Norm X = ∑ i ∈ nz, Real.sqrt (lam i) := by
      unfold schatten1Norm
      symm
      refine Finset.sum_subset (Finset.subset_univ nz) fun i _ hi => ?_
      have h0 : lam i = 0 := by
        simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      simp [h0]
    have htr_eq : ∑ i ∈ nz, lam i = ρ ^ 2 := by
      have htr_all : ∑ i : Fin n, lam i = ρ ^ 2 := by
        have hspec := hH_psd.isHermitian.spectral_theorem
        simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
        have hUTU : (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            hH_psd.isHermitian.eigenvectorUnitary = 1 := by
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_star_mul_self hH_psd.isHermitian.eigenvectorUnitary
        have h1 : (X * Xᵀ).trace = ∑ i : Fin n, lam i := by
          conv_lhs => rw [hspec]
          rw [Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
          rfl
        rw [← h1, ← frobNormSq_eq_trace_mul_transpose, hρsq]
      rw [← htr_all]
      refine Finset.sum_subset (Finset.subset_univ nz) fun i _ hi => ?_
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq nz (fun _ => (1 : ℝ)) (fun i => Real.sqrt (lam i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq : ∑ i ∈ nz, (Real.sqrt (lam i)) ^ 2 = ρ ^ 2 := by
      rw [← htr_eq]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hH_psd.eigenvalues_nonneg i)
    rw [hsum_sq, ← hs1_eq] at hcs
    have hcardR : (nz.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnz_card
    have hsq : (schatten1Norm X) ^ 2 ≤ (Real.sqrt (r : ℝ) * ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrR.le]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcardR (sq_nonneg ρ))
    nlinarith [schatten1Norm_nonneg X, mul_nonneg (Real.sqrt_nonneg (r : ℝ)) hρ_pos.le]
  -- Step 3: Verify hypotheses of `gyires_neighborhood_schatten1`.
  have hρ20 : ρ ≤ 1 / 20 := by
    have hr_neg : (r : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1R (by norm_num)
    calc ρ ≤ (1 / 50 : ℝ) * (r : ℝ) ^ (-(5 / 6 : ℝ)) := hball
      _ ≤ (1 / 50 : ℝ) * 1 := by linarith
      _ ≤ 1 / 20 := by norm_num
  have hs1_ball : schatten1Norm X ≤ (1 / 10 : ℝ) * ρ ^ (2 / 5 : ℝ) := by
    have h5 : (schatten1Norm X) ^ 5 ≤ ((1 / 10 : ℝ) * ρ ^ (2 / 5 : ℝ)) ^ 5 := by
      have h1 : (schatten1Norm X) ^ 5 ≤ (Real.sqrt (r : ℝ) * ρ) ^ 5 :=
        pow_le_pow_left₀ (schatten1Norm_nonneg X) hs1_le 5
      have hr52_ρ3 : (r : ℝ) ^ (5 / 2 : ℝ) * ρ ^ 3 ≤ 1 / 125000 := by
        have h3 := pow_le_pow_left₀ hρ_pos.le hball 3
        rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_mul hrR.le] at h3
        have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hrR.le (5 / 2 : ℝ))
        have hcancel : (r : ℝ) ^ (5 / 2 : ℝ) * ((1 / 50 : ℝ) ^ 3 * (r : ℝ) ^ (-(5 / 6 : ℝ) * (3 : ℕ))) =
            1 / 125000 := by
          have : (r : ℝ) ^ (5 / 2 : ℝ) * (r : ℝ) ^ (-(5 / 6 : ℝ) * (3 : ℕ)) = 1 := by
            rw [← Real.rpow_add hrR]; norm_num
          calc (r : ℝ) ^ (5 / 2 : ℝ) * ((1 / 50 : ℝ) ^ 3 * (r : ℝ) ^ (-(5 / 6 : ℝ) * (3 : ℕ)))
              = (1 / 50 : ℝ) ^ 3 * ((r : ℝ) ^ (5 / 2 : ℝ) * (r : ℝ) ^ (-(5 / 6 : ℝ) * (3 : ℕ))) := by ring
            _ = 1 / 125000 := by rw [this]; norm_num
        linarith
      have hpow5_eq : (Real.sqrt (r : ℝ) * ρ) ^ 5 = ((r : ℝ) ^ (5 / 2 : ℝ) * ρ ^ 3) * ρ ^ 2 := by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_mul hrR.le]
        have : (1 / 2 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 2 := by norm_num
        rw [this]; ring
      have hrhs5 : ((1 / 10 : ℝ) * ρ ^ (2 / 5 : ℝ)) ^ 5 = (1 / 100000 : ℝ) * ρ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ_pos.le]
        have : (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]; norm_num
      rw [hpow5_eq] at h1
      rw [hrhs5]
      calc (schatten1Norm X) ^ 5 ≤ ((r : ℝ) ^ (5 / 2 : ℝ) * ρ ^ 3) * ρ ^ 2 := h1
        _ ≤ (1 / 125000 : ℝ) * ρ ^ 2 := mul_le_mul_of_nonneg_right hr52_ρ3 (sq_nonneg ρ)
        _ ≤ (1 / 100000 : ℝ) * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
    linarith
  exact gyires_neighborhood_schatten1 hn hA hpos hρ20 hs1_ball

/-- Theorem T5(1) Strict Gyires Conjecture 20 Corollary on the Frobenius ball
`0 < ‖A - J_n‖_F ≤ (1 / 10) * n^(-5/12)` (`n ≥ 4`). -/
theorem gyires_neighborhood_frob_conj20 {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A)
    (hpos : 0 < frobNormSq (A - J_mat n))
    (hball : Real.sqrt (frobNormSq (A - J_mat n)) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (-(5 / 12 : ℝ))) :
    d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) <
      4 * A.permanent ^ 2 := by
  have h1 := (gyires_neighborhood_frob hn hA hpos hball).2
  have hT_frob : frobNormSq (Aᵀ - J_mat n) = frobNormSq (A - J_mat n) := by
    conv_lhs => rw [← J_mat_transpose n, ← Matrix.transpose_sub, frobNormSq_transpose]
  have h2 := (gyires_neighborhood_frob hn hA.transpose (hT_frob ▸ hpos) (hT_frob ▸ hball)).2
  exact gyiresConj20_strict_of_singleTerm h1 h2.le

end GyiresConjecture20
