import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Gyires's Permanent Ratio Conjecture (Minc Conjecture 20): Shared Core Definitions

This file defines the Birkhoff polytope predicate `IsDoublyStochastic`, the uniform matrix
`J_mat n`, the Van der Waerden constant `d_n n = n! / n^n`, the stronger single-term inequality
`gyiresSingleTerm`, and Gyires's Conjecture 20 `gyiresConj20`, together with fundamental
doubly-stochastic, permanent, and Frobenius-norm helper lemmas shared across all tracks.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Core Definitions -/

/-- An `n × n` real matrix is doubly stochastic if all entries are nonnegative and every row
and column sums to `1`. -/
def IsDoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

/-- The `n × n` uniform doubly stochastic matrix `J_n` with every entry equal to `1 / n`. -/
noncomputable def J_mat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (n : ℝ)

/-- The Van der Waerden constant `d_n = n! / n^n = per(J_n)`. -/
noncomputable def d_n (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ n

/-- The stronger single-term Gyires inequality `𝒢_n(A)`:
`d_n * per(A * Aᵀ) ≤ per(A)^2`. -/
def gyiresSingleTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  d_n n * (A * Aᵀ).permanent ≤ A.permanent ^ 2

/-- Gyires's Conjecture (1978, Minc Conjecture 20):
`d_n * (per(A * Aᵀ) + per(Aᵀ * A) + 2 * per(A * A)) ≤ 4 * per(A)^2`. -/
def gyiresConj20 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  d_n n * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤ 4 * A.permanent ^ 2

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i, ∑ j, (A i j)^2`. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

/-! ## Basic Properties of `d_n` and `J_mat` -/

lemma d_n_pos (n : ℕ) : 0 < d_n n := by
  unfold d_n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · positivity

lemma d_n_nonneg (n : ℕ) : 0 ≤ d_n n := (d_n_pos n).le

lemma d_n_ne_zero (n : ℕ) : d_n n ≠ 0 := (d_n_pos n).ne'

lemma d_n_one : d_n 1 = 1 := by unfold d_n; norm_num

lemma d_n_two : d_n 2 = 1 / 2 := by unfold d_n; norm_num

lemma d_n_three : d_n 3 = 2 / 9 := by unfold d_n; norm_num

lemma d_n_four : d_n 4 = 3 / 32 := by unfold d_n; norm_num

@[simp]
lemma J_mat_apply (n : ℕ) (i j : Fin n) : J_mat n i j = (1 : ℝ) / (n : ℝ) := rfl

@[simp]
lemma J_mat_transpose (n : ℕ) : (J_mat n)ᵀ = J_mat n := by
  ext i j; rfl

lemma J_mat_isDoublyStochastic {n : ℕ} (hn : 0 < n) : IsDoublyStochastic (J_mat n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n), fun _ => ?_, fun _ => ?_⟩
  · simp [J_mat, hn']
  · simp [J_mat, hn']

lemma J_mat_permanent (n : ℕ) : (J_mat n).permanent = d_n n := by
  unfold Matrix.permanent d_n
  simp only [J_mat_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  rw [div_pow, one_pow, mul_one_div]

lemma J_mat_mul_self {n : ℕ} (hn : 0 < n) : J_mat n * J_mat n = J_mat n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  simp [Matrix.mul_apply, J_mat, hn']

/-! ## Basic Properties of `IsDoublyStochastic` -/

lemma IsDoublyStochastic.nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (i j : Fin n) : 0 ≤ A i j :=
  hA.1 i j

lemma IsDoublyStochastic.row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (i : Fin n) : ∑ j, A i j = 1 :=
  hA.2.1 i

lemma IsDoublyStochastic.col_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (j : Fin n) : ∑ i, A i j = 1 :=
  hA.2.2 j

lemma IsDoublyStochastic.le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (i j : Fin n) : A i j ≤ 1 := by
  rw [← hA.row_sum i]
  exact Finset.single_le_sum (fun k _ => hA.nonneg i k) (Finset.mem_univ j)

lemma IsDoublyStochastic.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : IsDoublyStochastic Aᵀ :=
  ⟨fun i j => hA.nonneg j i, fun i => hA.col_sum i, fun j => hA.row_sum j⟩

lemma IsDoublyStochastic.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (A * B) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.nonneg i k) (hB.nonneg k j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.row_sum, mul_one, hA.row_sum]
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.col_sum, one_mul, hB.col_sum]

lemma IsDoublyStochastic.one (n : ℕ) : IsDoublyStochastic (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]

lemma IsDoublyStochastic.submatrix_perm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (σ τ : Equiv.Perm (Fin n)) :
    IsDoublyStochastic (A.submatrix σ τ) := by
  refine ⟨fun i j => hA.nonneg (σ i) (τ j), fun i => ?_, fun j => ?_⟩
  · simpa [Matrix.submatrix_apply] using
      (Equiv.sum_comp τ (fun k => A (σ i) k)).trans (hA.row_sum (σ i))
  · simpa [Matrix.submatrix_apply] using
      (Equiv.sum_comp σ (fun k => A k (τ j))).trans (hA.col_sum (τ j))

lemma IsDoublyStochastic.convex {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDoublyStochastic ((1 - t) • A + t • B) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h1t (hA.nonneg i j)) (mul_nonneg ht0 (hB.nonneg i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.row_sum, hB.row_sum]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.col_sum, hB.col_sum]
    ring

lemma IsDoublyStochastic.J_mat_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : J_mat n * A = J_mat n := by
  ext i j
  simp only [Matrix.mul_apply, J_mat_apply, ← Finset.mul_sum, hA.col_sum, mul_one]

lemma IsDoublyStochastic.mul_J_mat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : A * J_mat n = J_mat n := by
  ext i j
  simp only [Matrix.mul_apply, J_mat_apply, ← Finset.sum_mul, hA.row_sum, one_mul]

lemma IsDoublyStochastic.sub_J_mat_row_sum {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A) (i : Fin n) :
    ∑ j, (A - J_mat n) i j = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA.row_sum,
    (J_mat_isDoublyStochastic hn).row_sum, sub_self]

lemma IsDoublyStochastic.sub_J_mat_col_sum {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDoublyStochastic A) (j : Fin n) :
    ∑ i, (A - J_mat n) i j = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA.col_sum,
    (J_mat_isDoublyStochastic hn).col_sum, sub_self]

/-! ## Permanent Helper Lemmas -/

lemma permanent_nonneg_of_nonneg {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ A.permanent := by
  unfold Matrix.permanent
  exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA (σ i) i

lemma IsDoublyStochastic.permanent_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsDoublyStochastic A) : 0 ≤ A.permanent :=
  permanent_nonneg_of_nonneg hA.nonneg

lemma permanent_eq_sum_row {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommSemiring R] (A : Matrix n n R) :
    A.permanent = ∑ σ : Equiv.Perm n, ∏ i : n, A i (σ i) := by
  rw [← Matrix.permanent_transpose]
  rfl

lemma permanent_submatrix_perm {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommSemiring R] (A : Matrix n n R) (σ τ : Equiv.Perm n) :
    (A.submatrix σ τ).permanent = A.permanent := by
  have h : A.submatrix σ τ = (A.submatrix σ id).submatrix id τ := by
    ext i j; rfl
  rw [h, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

lemma permanent_mul_transpose_submatrix_perm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (σ τ : Equiv.Perm (Fin n)) :
    (A.submatrix σ τ * (A.submatrix σ τ)ᵀ).permanent = (A * Aᵀ).permanent := by
  have h : A.submatrix σ τ * (A.submatrix σ τ)ᵀ = (A * Aᵀ).submatrix σ σ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp τ (fun k => A (σ i) k * A (σ j) k)
  rw [h, permanent_submatrix_perm]

/-! ## Frobenius Norm Helper Lemmas -/

lemma frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    unfold frobNormSq at h
    have hi : ∑ j' : Fin n, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg (A i j')).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobNormSq]

lemma frobNormSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma frobNormSq_eq_trace_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = (A * Aᵀ).trace := by
  unfold frobNormSq
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

lemma frobNormSq_sub_J_mat_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (A - J_mat n) = 0 ↔ A = J_mat n := by
  rw [frobNormSq_eq_zero_iff, sub_eq_zero]

/-! ## Gyires Inequalities at `J_mat n` and Explicit Order-3 / Order-4 Forms -/

lemma gyiresSingleTerm_J_mat_eq {n : ℕ} (hn : 0 < n) :
    d_n n * (J_mat n * (J_mat n)ᵀ).permanent = (J_mat n).permanent ^ 2 := by
  rw [J_mat_transpose, J_mat_mul_self hn, J_mat_permanent, sq]

lemma gyiresConj20_J_mat_eq {n : ℕ} (hn : 0 < n) :
    d_n n * ((J_mat n * (J_mat n)ᵀ).permanent + ((J_mat n)ᵀ * J_mat n).permanent +
      2 * (J_mat n * J_mat n).permanent) = 4 * (J_mat n).permanent ^ 2 := by
  rw [J_mat_transpose, J_mat_mul_self hn, J_mat_permanent]
  ring

lemma gyiresSingleTerm_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gyiresSingleTerm A ↔ 2 * (A * Aᵀ).permanent ≤ 9 * A.permanent ^ 2 := by
  unfold gyiresSingleTerm
  rw [d_n_three]
  constructor <;> intro h <;> linarith

lemma gyiresConj20_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gyiresConj20 A ↔
      2 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤
        36 * A.permanent ^ 2 := by
  unfold gyiresConj20
  rw [d_n_three]
  constructor <;> intro h <;> linarith

lemma gyiresSingleTerm_four_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    gyiresSingleTerm A ↔ 3 * (A * Aᵀ).permanent ≤ 32 * A.permanent ^ 2 := by
  unfold gyiresSingleTerm
  rw [d_n_four]
  constructor <;> intro h <;> linarith

lemma gyiresConj20_four_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    gyiresConj20 A ↔
      3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤
        128 * A.permanent ^ 2 := by
  unfold gyiresConj20
  rw [d_n_four]
  constructor <;> intro h <;> linarith

end GyiresConjecture20
