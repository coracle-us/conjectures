import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: Complete Zero-Computer Resolution at `n = 3` (Theorem T4, Lemmas L4–L5)

This file gives a 100% elementary, self-contained, zero-computer proof of:
- **Lemma L4:** Exact `n = 3` decomposition
  `per(J_3 + X) = 2/9 + (1/6) ‖X‖_F^2 + (2/3) ∑ X_{ij}^3`, Schur cubic nonnegativity
  `∑ (X Xᵀ)_{ij}^3 ≥ (9/4) Y_{00} Y_{11} Y_{22} ≥ 0`, and exact strict concavity on `[0, 1]`
  of `F_B(t) = 9 (per(A_t) - per(A_t A_tᵀ)) / t^2`.
- **Lemma L5:** Exact boundary face positivity on `∂Ω_3` (`B_{22} = 0`) via the 16-sextic
  degree-`(3, 3)` Bernstein decomposition of `Q(x, y, s, t)` with exact equality characterization.
- **Theorem T4:** For every `A ∈ Ω_3`:
  1. `vanDerWaerden_order3`: `2/9 ≤ per(A)`, equality iff `A = J_mat 3`.
  2. `permanent_contraction_order3`: `per(A * Aᵀ) ≤ per(A)`, equality iff `A = J_mat 3`,
     `A` is a permutation matrix, or `A = (1/2) • (P₁ + P₂)` for distinct permutation matrices.
  3. `gyires_single_term_order3`: `gyiresSingleTerm A`, equality iff `A = J_mat 3`.
  4. `gyires_conjecture20_order3`: `gyiresConj20 A`, equality iff `A = J_mat 3`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20

/-! ## Section 1: Explicit `3 × 3` Permanent and Permutation Matrices -/

/-- The permutation matrix associated to `σ : Equiv.Perm (Fin n)` with `(i, j)` entry `1` iff
`σ i = j`. -/
def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- Predicate asserting that `P` is an `n × n` permutation matrix. -/
def IsPermMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), P = permMat σ

lemma permMat_submatrix {n : ℕ} (σ ρ τ : Equiv.Perm (Fin n)) :
    (permMat σ).submatrix ρ τ = permMat (τ.symm * σ * ρ) := by
  ext i j
  simp only [permMat, Matrix.submatrix_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  have hiff : σ (ρ i) = τ j ↔ τ.symm (σ (ρ i)) = j := by
    constructor
    · intro h; rw [h, Equiv.symm_apply_apply]
    · intro h; rw [← h, Equiv.apply_symm_apply]
  by_cases h : τ.symm (σ (ρ i)) = j
  · simp [hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma isPermMatrix_submatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsPermMatrix P) (ρ τ : Equiv.Perm (Fin n)) :
    IsPermMatrix (P.submatrix ρ τ) := by
  rcases hP with ⟨σ, rfl⟩
  exact ⟨τ.symm * σ * ρ, permMat_submatrix σ ρ τ⟩

lemma isPermMatrix_submatrix_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (ρ τ : Equiv.Perm (Fin n)) :
    IsPermMatrix (P.submatrix ρ τ) ↔ IsPermMatrix P := by
  constructor
  · intro h
    have hback : (P.submatrix ρ τ).submatrix ρ.symm τ.symm = P := by
      ext i j; simp
    rw [← hback]
    exact isPermMatrix_submatrix h ρ.symm τ.symm
  · intro h
    exact isPermMatrix_submatrix h ρ τ

lemma permMat_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat σ * (permMat σ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
      simp [hij, hne]
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_permanent {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permMat σ).permanent = 1 := by
  have h : permMat σ = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ (1 : Equiv.Perm (Fin n)) := by
    ext i j
    simp [permMat, Matrix.one_apply]
  rw [h, permanent_submatrix_perm, Matrix.permanent_one]

/-- Explicit expansion of the permanent of a `3 × 3` matrix. -/
lemma permanent_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.permanent =
      M 0 0 * (M 1 1 * M 2 2 + M 1 2 * M 2 1) +
      M 0 1 * (M 1 0 * M 2 2 + M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 + M 1 1 * M 2 0) := by
  rw [permanent_eq_sum_row]
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p0, p1, p2, p3, p4, p5} := by
    decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, p0, p1, p2, p3, p4, p5, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply]
  have h10 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have h11 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have h12 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have h20 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have h21 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have h22 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have h30 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have h31 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h32 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

private lemma permMat_midpoint_eq_order3 (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    let A := ((1 / 2 : ℝ) • (permMat σ₁ + permMat σ₂))
    (A * Aᵀ).permanent = A.permanent := by
  intro A
  have hsub : A.submatrix (1 : Equiv.Perm (Fin 3)) σ₁ =
      (1 / 2 : ℝ) • (permMat 1 + permMat (σ₁.symm * σ₂)) := by
    ext i j
    have h1 := congr_fun (congr_fun (permMat_submatrix σ₁ 1 σ₁) i) j
    have h2 := congr_fun (congr_fun (permMat_submatrix σ₂ 1 σ₁) i) j
    simp only [A, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
    have hinv : σ₁.symm * σ₁ * 1 = (1 : Equiv.Perm (Fin 3)) := by ext x; simp
    have hmul : σ₁.symm * σ₂ * 1 = σ₁.symm * σ₂ := by ext x; simp
    rw [hinv, hmul]
  rw [← permanent_mul_transpose_submatrix_perm A 1 σ₁, ← permanent_submatrix_perm A 1 σ₁, hsub]
  generalize hτeq : σ₁.symm * σ₂ = τ
  have hτ : τ ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
      Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) := by
    have : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 1 2, Equiv.swap 0 1,
         Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
         Equiv.swap 0 2} := by decide
    rw [← this]
    exact Finset.mem_univ τ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [permanent_fin3, permanent_fin3]
    simp [Matrix.mul_apply, permMat, Fin.sum_univ_three]
    norm_num
  all_goals
    rw [permanent_fin3, permanent_fin3]
    simp [Matrix.mul_apply, permMat, Fin.sum_univ_three, Equiv.swap_apply_def]
    norm_num

/-! ## Section 2: Lemma L4 — Exact `n = 3` Decomposition & Strict Concavity in `t` -/

/-- Cube sum `∑ i, ∑ j, (X i j)^3`. -/
def cubeSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3

/-- Lemma L4(1): Exact permanent expansion of `J_3 + X` for zero-row/column-sum `X`. -/
lemma permanent_J3_add (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, X i j = 0)
    (hcol : ∀ j : Fin 3, ∑ i : Fin 3, X i j = 0) :
    (J_mat 3 + X).permanent = 2 / 9 + (1 / 6) * frobNormSq X + (2 / 3) * cubeSum X := by
  have hr0 : X 0 0 + X 0 1 + X 0 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 0
  have hr1 : X 1 0 + X 1 1 + X 1 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 1
  have hc0 : X 0 0 + X 1 0 + X 2 0 = 0 := by simpa [Fin.sum_univ_three] using hcol 0
  have hc1 : X 0 1 + X 1 1 + X 2 1 = 0 := by simpa [Fin.sum_univ_three] using hcol 1
  have hc2 : X 0 2 + X 1 2 + X 2 2 = 0 := by simpa [Fin.sum_univ_three] using hcol 2
  have h02 : X 0 2 = -(X 0 0 + X 0 1) := by linarith
  have h12 : X 1 2 = -(X 1 0 + X 1 1) := by linarith
  have h20 : X 2 0 = -(X 0 0 + X 1 0) := by linarith
  have h21 : X 2 1 = -(X 0 1 + X 1 1) := by linarith
  have h22 : X 2 2 = X 0 0 + X 0 1 + X 1 0 + X 1 1 := by linarith
  rw [permanent_fin3]
  unfold frobNormSq cubeSum
  simp only [Matrix.add_apply, J_mat_apply, Fin.sum_univ_three, Nat.cast_ofNat]
  rw [h02, h12, h20, h21, h22]
  ring

/-- Degree-3 Schur inequality for nonnegative reals `x, y, z`. -/
lemma schur_deg3_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ 3 + y ^ 3 + z ^ 3 - x ^ 2 * y - x * y ^ 2 - x ^ 2 * z - x * z ^ 2 -
      y ^ 2 * z - y * z ^ 2 + 3 * x * y * z := by
  have hsym : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ a → c ≤ b →
      0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a * b ^ 2 - a ^ 2 * c - a * c ^ 2 -
        b ^ 2 * c - b * c ^ 2 + 3 * a * b * c := by
    intro a b c ha hb hc hca hcb
    have hid : a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a * b ^ 2 - a ^ 2 * c - a * c ^ 2 -
        b ^ 2 * c - b * c ^ 2 + 3 * a * b * c =
        (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by ring
    rw [hid]
    have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ c * (a - c) * (b - c) := mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
    linarith
  rcases le_total z x with hzx | hxz
  · rcases le_total z y with hzy | hyz
    · exact hsym x y z hx hy hz hzx hzy
    · have := hsym x z y hx hz hy (hyz.trans hzx) hyz
      linarith
  · rcases le_total x y with hxy | hyx
    · have := hsym y z x hy hz hx hxy hxz
      linarith
    · have := hsym x z y hx hz hy hyx (hyx.trans hxz)
      linarith

/-- Lemma L4(2): For any symmetric `3 × 3` matrix `Y` with zero row sums and nonnegative diagonal
(in particular `Y = X * Xᵀ`), `∑ Y_{ij}^3 ≥ (9/4) Y_{00} Y_{11} Y_{22} ≥ 0`. -/
lemma cubeSum_symm_zeroSum_ge (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (hYsymm : Yᵀ = Y)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, Y i j = 0)
    (hdiag : ∀ i : Fin 3, 0 ≤ Y i i) :
    (9 / 4 : ℝ) * (Y 0 0 * Y 1 1 * Y 2 2) ≤ cubeSum Y := by
  have h10 : Y 1 0 = Y 0 1 := congr_fun (congr_fun hYsymm 0) 1
  have h20 : Y 2 0 = Y 0 2 := congr_fun (congr_fun hYsymm 0) 2
  have h21 : Y 2 1 = Y 1 2 := congr_fun (congr_fun hYsymm 1) 2
  have hr0 : Y 0 0 + Y 0 1 + Y 0 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 0
  have hr1 : Y 1 0 + Y 1 1 + Y 1 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 1
  have hr2 : Y 2 0 + Y 2 1 + Y 2 2 = 0 := by simpa [Fin.sum_univ_three] using hrow 2
  set x := Y 0 0
  set y := Y 1 1
  set z := Y 2 2
  have h01 : Y 0 1 = -(x + y - z) / 2 := by linarith
  have h02 : Y 0 2 = -(x + z - y) / 2 := by linarith
  have h12 : Y 1 2 = -(y + z - x) / 2 := by linarith
  have hschur := schur_deg3_nonneg (hdiag 0) (hdiag 1) (hdiag 2)
  have hid :
      cubeSum Y - (9 / 4 : ℝ) * (x * y * z) =
      (3 / 4 : ℝ) * (x ^ 3 + y ^ 3 + z ^ 3 - x ^ 2 * y - x * y ^ 2 - x ^ 2 * z - x * z ^ 2 -
        y ^ 2 * z - y * z ^ 2 + 3 * x * y * z) := by
    unfold cubeSum
    simp only [Fin.sum_univ_three]
    rw [h10, h20, h21, h01, h02, h12]
    ring
  linarith

lemma cubeSum_mul_transpose_nonneg (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hcol : ∀ j : Fin 3, ∑ i : Fin 3, X i j = 0) :
    0 ≤ cubeSum (X * Xᵀ) := by
  have hYsymm : (X * Xᵀ)ᵀ = X * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hYrow : ∀ i : Fin 3, ∑ j : Fin 3, (X * Xᵀ) i j = 0 := by
    intro i
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  have hYdiag : ∀ i : Fin 3, 0 ≤ (X * Xᵀ) i i := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (X i k)
  have hge := cubeSum_symm_zeroSum_ge (X * Xᵀ) hYsymm hYrow hYdiag
  have hprod : 0 ≤ (9 / 4 : ℝ) * ((X * Xᵀ) 0 0 * (X * Xᵀ) 1 1 * (X * Xᵀ) 2 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hYdiag 0) (hYdiag 1)) (hYdiag 2))
  linarith

/-- Lemma L4(3) (algebraic strict concavity along rays `A_t = (1 - t) J_3 + t B`):
For `B = J_3 + X₀ ∈ Ω_3 \ {J_3}` and `t ∈ (0, 1)`, the normalized gap
`F_B(t) = 9 (per(A_t) - per(A_t A_tᵀ)) / t^2` satisfies
`F_B(t) > (1 - t) * ((3/2) ‖X₀‖_F^2) + t * 9 (per(B) - per(B Bᵀ))`. -/
lemma ray_gap_strict_concave_order3 (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : IsDoublyStochastic B) (hBne : B ≠ J_mat 3)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let A := (1 - t) • J_mat 3 + t • B
    let X₀ := B - J_mat 3
    (1 - t) * ((3 / 2 : ℝ) * frobNormSq X₀) + t * (9 * (B.permanent - (B * Bᵀ).permanent)) <
      9 * (A.permanent - (A * Aᵀ).permanent) / t ^ 2 := by
  intro A X₀
  have hXrow : ∀ i : Fin 3, ∑ j : Fin 3, X₀ i j = 0 := hB.sub_J_mat_row_sum (by norm_num)
  have hXcol : ∀ j : Fin 3, ∑ i : Fin 3, X₀ i j = 0 := hB.sub_J_mat_col_sum (by norm_num)
  set Y₀ := X₀ * X₀ᵀ
  have hYrow : ∀ i : Fin 3, ∑ j : Fin 3, Y₀ i j = 0 := by
    intro i
    simp_rw [Y₀, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hXcol, mul_zero, Finset.sum_const_zero]
  have hYcol : ∀ j : Fin 3, ∑ i : Fin 3, Y₀ i j = 0 := by
    intro j
    simp_rw [Y₀, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hXcol, zero_mul, Finset.sum_const_zero]
  have hJX : J_mat 3 * X₀ᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, J_mat_apply, ← Finset.mul_sum, hXrow]
  have hXJ : X₀ * J_mat 3 = 0 := by
    ext i j
    simp [Matrix.mul_apply, J_mat_apply, ← Finset.sum_mul, hXrow]
  have hA_eq : A = J_mat 3 + t • X₀ := by
    ext i j
    simp only [A, X₀, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hB_eq : B = J_mat 3 + X₀ := by
    ext i j; simp [X₀]
  have hBBT_eq : B * Bᵀ = J_mat 3 + Y₀ := by
    rw [hB_eq, Matrix.transpose_add, J_mat_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, J_mat_mul_self (by norm_num), hJX, hXJ]
    simp [Y₀]
  have hAAT_eq : A * Aᵀ = J_mat 3 + (t ^ 2) • Y₀ := by
    rw [hA_eq, Matrix.transpose_add, Matrix.transpose_smul, J_mat_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, J_mat_mul_self (by norm_num),
      Matrix.mul_smul, Matrix.smul_mul, hJX, hXJ, smul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  have hfrob_smul : ∀ (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      frobNormSq (c • M) = c ^ 2 * frobNormSq M := by
    intro c M
    unfold frobNormSq
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hcube_smul : ∀ (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      cubeSum (c • M) = c ^ 3 * cubeSum M := by
    intro c M
    unfold cubeSum
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hsmul_row : ∀ (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, ∑ j, M i j = 0) → (∀ i, ∑ j, (c • M) i j = 0) := by
    intro c M hM i
    simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM, mul_zero]
  have hsmul_col : ∀ (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ j, ∑ i, M i j = 0) → (∀ j, ∑ i, (c • M) i j = 0) := by
    intro c M hM j
    simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM, mul_zero]
  have hperB : B.permanent = 2 / 9 + (1 / 6) * frobNormSq X₀ + (2 / 3) * cubeSum X₀ := by
    rw [hB_eq]; exact permanent_J3_add X₀ hXrow hXcol
  have hperBBT : (B * Bᵀ).permanent = 2 / 9 + (1 / 6) * frobNormSq Y₀ + (2 / 3) * cubeSum Y₀ := by
    rw [hBBT_eq]; exact permanent_J3_add Y₀ hYrow hYcol
  have hperA : A.permanent =
      2 / 9 + (1 / 6) * (t ^ 2 * frobNormSq X₀) + (2 / 3) * (t ^ 3 * cubeSum X₀) := by
    rw [hA_eq, permanent_J3_add (t • X₀) (hsmul_row t X₀ hXrow) (hsmul_col t X₀ hXcol),
      hfrob_smul, hcube_smul]
  have hperAAT : (A * Aᵀ).permanent =
      2 / 9 + (1 / 6) * (t ^ 4 * frobNormSq Y₀) + (2 / 3) * (t ^ 6 * cubeSum Y₀) := by
    rw [hAAT_eq, permanent_J3_add ((t ^ 2) • Y₀) (hsmul_row _ Y₀ hYrow) (hsmul_col _ Y₀ hYcol),
      hfrob_smul, hcube_smul]
    ring
  have hY0_pos : 0 < frobNormSq Y₀ := by
    have hX0_pos : 0 < frobNormSq X₀ :=
      lt_of_le_of_ne (frobNormSq_nonneg X₀) (fun h => hBne ((frobNormSq_sub_J_mat_eq_zero_iff B).mp h.symm))
    have htr : ∑ i : Fin 3, Y₀ i i = frobNormSq X₀ := by
      rw [frobNormSq_eq_trace_mul_transpose]; rfl
    have hex : ∃ i : Fin 3, 0 < Y₀ i i := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin 3, Y₀ i i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hle : (Y₀ i₀ i₀) ^ 2 ≤ frobNormSq Y₀ := by
      unfold frobNormSq
      have h1 : (Y₀ i₀ i₀) ^ 2 ≤ ∑ j : Fin 3, (Y₀ i₀ j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (Y₀ i₀ j)) (Finset.mem_univ i₀)
      have h2 : ∑ j : Fin 3, (Y₀ i₀ j) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (Y₀ i j) ^ 2 :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (Y₀ i j))
          (Finset.mem_univ i₀)
      exact h1.trans h2
    nlinarith
  have hcubeY_nonneg : 0 ≤ cubeSum Y₀ := cubeSum_mul_transpose_nonneg X₀ hXcol
  have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht0 2).ne'
  have hdiff :
      9 * (A.permanent - (A * Aᵀ).permanent) / t ^ 2 -
      ((1 - t) * ((3 / 2 : ℝ) * frobNormSq X₀) + t * (9 * (B.permanent - (B * Bᵀ).permanent))) =
      t * (1 - t) * ((3 / 2 : ℝ) * frobNormSq Y₀ + 6 * cubeSum Y₀ * (1 + t + t ^ 2)) := by
    rw [hperA, hperAAT, hperB, hperBBT]
    field_simp [ht2_ne]
    ring
  have hpos :
      0 < t * (1 - t) * ((3 / 2 : ℝ) * frobNormSq Y₀ + 6 * cubeSum Y₀ * (1 + t + t ^ 2)) := by
    have h1 : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have h2 : 0 ≤ 6 * cubeSum Y₀ * (1 + t + t ^ 2) := by positivity
    nlinarith
  linarith

/-! ## Section 3: Lemma L5 — Exact Boundary Face Positivity on `∂Ω_3` -/

/-- Exact quartic/sextic auxiliary polynomial `E(x, y, p, q)` from Lemma L5(3). -/
def E_poly (x y p q : ℝ) : ℝ :=
  12 * (p + q) ^ 3 - (x ^ 2 + y ^ 2) * (60 * p ^ 2 + 168 * p * q + 60 * q ^ 2)
  - 24 * x * y * (p ^ 2 + 18 * p * q + q ^ 2)
  + 48 * (x ^ 4 * p + y ^ 4 * q) + 144 * (x ^ 4 * q + y ^ 4 * p)
  + 64 * x ^ 2 * y ^ 2 * (p + q)
  - 96 * x * y * (x ^ 2 * p + y ^ 2 * q) + 352 * x * y * (x ^ 2 * q + y ^ 2 * p)
  + 128 * x * y * (x ^ 2 - y ^ 2) ^ 2

/-- AM-GM lower-bound polynomial `Q(x, y, s, t)` from Lemma L5(5). -/
noncomputable def Q_poly (x y s t : ℝ) : ℝ :=
  E_poly x y (s * x ^ 2) (t * y ^ 2) - 96 * x ^ 3 * y ^ 3 * s * t * (1 - (s + t) / 2)

/-- The 16 explicit nonnegative homogeneous sextic Bernstein coefficients `B_{i,j}(x, y)`. -/
def B00 (x y : ℝ) : ℝ := 128 * x * y * (x ^ 2 - y ^ 2) ^ 2
def B01 (x y : ℝ) : ℝ :=
  288 * x * y * (x ^ 2 - y ^ 2) ^ 2 + 48 * y ^ 6 + 64 * x ^ 2 * y ^ 4 + 160 * x ^ 3 * y ^ 3 +
  144 * x ^ 4 * y ^ 2 + 96 * x ^ 5 * y
def B02 (x y : ℝ) : ℝ :=
  32 * x ^ 2 * y ^ 2 * (x - y) ^ 2 + 36 * y ^ 6 + 168 * x * y ^ 5 + 36 * x ^ 2 * y ^ 4 +
  256 * x ^ 4 * y ^ 2 + 384 * x ^ 5 * y
def B03 (x y : ℝ) : ℝ :=
  8 * x * y ^ 5 + 4 * x ^ 2 * y ^ 4 + 96 * x ^ 3 * y ^ 3 + 144 * x ^ 4 * y ^ 2 + 128 * x ^ 5 * y
def B11 (x y : ℝ) : ℝ :=
  360 * x ^ 2 * y ^ 2 * (x - y) ^ 2 + 144 * (x ^ 6 + y ^ 6) + 864 * x * y * (x ^ 4 + y ^ 4) +
  96 * x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2)
def B12 (x y : ℝ) : ℝ :=
  72 * x ^ 2 * y ^ 2 * (x - y) ^ 2 + 108 * y ^ 6 + 504 * x * y ^ 5 + 264 * x ^ 2 * y ^ 4 +
  648 * x ^ 4 * y ^ 2 + 864 * x ^ 5 * y + 144 * x ^ 6
def B13 (x y : ℝ) : ℝ :=
  24 * x * y ^ 5 + 24 * x ^ 2 * y ^ 4 + 160 * x ^ 3 * y ^ 3 + 328 * x ^ 4 * y ^ 2 +
  288 * x ^ 5 * y + 48 * x ^ 6
def B22 (x y : ℝ) : ℝ :=
  108 * (x ^ 6 + y ^ 6) + 504 * x * y * (x ^ 4 + y ^ 4) + 468 * x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2)
def B23 (x y : ℝ) : ℝ :=
  24 * x * y ^ 5 + 36 * x ^ 2 * y ^ 4 + 80 * x ^ 3 * y ^ 3 + 200 * x ^ 4 * y ^ 2 +
  168 * x ^ 5 * y + 36 * x ^ 6
def B33 (x y : ℝ) : ℝ :=
  8 * x * y ^ 5 + 16 * x ^ 2 * y ^ 4 + 16 * x ^ 3 * y ^ 3 + 16 * x ^ 4 * y ^ 2 + 8 * x ^ 5 * y

/-- Degree-`(3, 3)` Bernstein reconstruction of `Q(x, y, s, t)`. -/
def Q_bernstein (x y s t : ℝ) : ℝ :=
  let s0 := (1 - s) ^ 3
  let s1 := s * (1 - s) ^ 2
  let s2 := s ^ 2 * (1 - s)
  let s3 := s ^ 3
  let t0 := (1 - t) ^ 3
  let t1 := t * (1 - t) ^ 2
  let t2 := t ^ 2 * (1 - t)
  let t3 := t ^ 3
  B00 x y * (s0 * t0) + B01 x y * (s0 * t1) + B02 x y * (s0 * t2) + B03 x y * (s0 * t3) +
  B01 y x * (s1 * t0) + B11 x y * (s1 * t1) + B12 x y * (s1 * t2) + B13 x y * (s1 * t3) +
  B02 y x * (s2 * t0) + B12 y x * (s2 * t1) + B22 x y * (s2 * t2) + B23 x y * (s2 * t3) +
  B03 y x * (s3 * t0) + B13 y x * (s3 * t1) + B23 y x * (s3 * t2) + B33 x y * (s3 * t3)

/-- Exact polynomial identity `Q_poly x y s t = Q_bernstein x y s t` over `ℝ`. -/
lemma Q_poly_eq_bernstein (x y s t : ℝ) : Q_poly x y s t = Q_bernstein x y s t := by
  unfold Q_poly E_poly Q_bernstein B00 B01 B02 B03 B11 B12 B13 B22 B23 B33
  ring

/-- Abstract positivity and zero-locus lemma for a 16-term degree-`(3, 3)` Bernstein sum
with `b00 ≥ 0` and all 15 other coefficients strictly positive. -/
private lemma bernstein16_nonneg_and_eq
    {b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 s t : ℝ}
    (hb00 : 0 ≤ b00)
    (hb01 : 0 < b01) (hb02 : 0 < b02) (hb03 : 0 < b03)
    (hb10 : 0 < b10) (hb11 : 0 < b11) (hb12 : 0 < b12) (hb13 : 0 < b13)
    (hb20 : 0 < b20) (hb21 : 0 < b21) (hb22 : 0 < b22) (hb23 : 0 < b23)
    (hb30 : 0 < b30) (hb31 : 0 < b31) (hb32 : 0 < b32) (hb33 : 0 < b33)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s0 := (1 - s) ^ 3
    let s1 := s * (1 - s) ^ 2
    let s2 := s ^ 2 * (1 - s)
    let s3 := s ^ 3
    let t0 := (1 - t) ^ 3
    let t1 := t * (1 - t) ^ 2
    let t2 := t ^ 2 * (1 - t)
    let t3 := t ^ 3
    let S :=
      b00 * (s0 * t0) + b01 * (s0 * t1) + b02 * (s0 * t2) + b03 * (s0 * t3) +
      b10 * (s1 * t0) + b11 * (s1 * t1) + b12 * (s1 * t2) + b13 * (s1 * t3) +
      b20 * (s2 * t0) + b21 * (s2 * t1) + b22 * (s2 * t2) + b23 * (s2 * t3) +
      b30 * (s3 * t0) + b31 * (s3 * t1) + b32 * (s3 * t2) + b33 * (s3 * t3)
    0 ≤ S ∧ (S = 0 → s = 0 ∧ t = 0 ∧ b00 = 0) := by
  intro s0 s1 s2 s3 t0 t1 t2 t3 S
  have hs' : 0 ≤ 1 - s := by linarith
  have ht' : 0 ≤ 1 - t := by linarith
  have hs0_nn : 0 ≤ s0 := pow_nonneg hs' 3
  have hs1_nn : 0 ≤ s1 := mul_nonneg hs0 (pow_nonneg hs' 2)
  have hs2_nn : 0 ≤ s2 := mul_nonneg (pow_nonneg hs0 2) hs'
  have hs3_nn : 0 ≤ s3 := pow_nonneg hs0 3
  have ht0_nn : 0 ≤ t0 := pow_nonneg ht' 3
  have ht1_nn : 0 ≤ t1 := mul_nonneg ht0 (pow_nonneg ht' 2)
  have ht2_nn : 0 ≤ t2 := mul_nonneg (pow_nonneg ht0 2) ht'
  have ht3_nn : 0 ≤ t3 := pow_nonneg ht0 3
  -- Bound the 15 strictly positive coefficients below by their positive minimum `m`.
  let m1 := min (min b01 b02) (min b03 b10)
  let m2 := min (min b11 b12) (min b13 b20)
  let m3 := min (min b21 b22) (min b23 b30)
  let m4 := min (min b31 b32) b33
  let m := min (min m1 m2) (min m3 m4)
  have hm1_pos : 0 < m1 := lt_min (lt_min hb01 hb02) (lt_min hb03 hb10)
  have hm2_pos : 0 < m2 := lt_min (lt_min hb11 hb12) (lt_min hb13 hb20)
  have hm3_pos : 0 < m3 := lt_min (lt_min hb21 hb22) (lt_min hb23 hb30)
  have hm4_pos : 0 < m4 := lt_min (lt_min hb31 hb32) hb33
  have hm_pos : 0 < m := lt_min (lt_min hm1_pos hm2_pos) (lt_min hm3_pos hm4_pos)
  have hm_le_m1 : m ≤ m1 := (min_le_left _ _).trans (min_le_left _ _)
  have hm_le_m2 : m ≤ m2 := (min_le_left _ _).trans (min_le_right _ _)
  have hm_le_m3 : m ≤ m3 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le_m4 : m ≤ m4 := (min_le_right _ _).trans (min_le_right _ _)
  have h01 : m * (s0 * t1) ≤ b01 * (s0 * t1) :=
    mul_le_mul_of_nonneg_right (hm_le_m1.trans ((min_le_left _ _).trans (min_le_left _ _))) (mul_nonneg hs0_nn ht1_nn)
  have h02 : m * (s0 * t2) ≤ b02 * (s0 * t2) :=
    mul_le_mul_of_nonneg_right (hm_le_m1.trans ((min_le_left _ _).trans (min_le_right _ _))) (mul_nonneg hs0_nn ht2_nn)
  have h03 : m * (s0 * t3) ≤ b03 * (s0 * t3) :=
    mul_le_mul_of_nonneg_right (hm_le_m1.trans ((min_le_right _ _).trans (min_le_left _ _))) (mul_nonneg hs0_nn ht3_nn)
  have h10 : m * (s1 * t0) ≤ b10 * (s1 * t0) :=
    mul_le_mul_of_nonneg_right (hm_le_m1.trans ((min_le_right _ _).trans (min_le_right _ _))) (mul_nonneg hs1_nn ht0_nn)
  have h11 : m * (s1 * t1) ≤ b11 * (s1 * t1) :=
    mul_le_mul_of_nonneg_right (hm_le_m2.trans ((min_le_left _ _).trans (min_le_left _ _))) (mul_nonneg hs1_nn ht1_nn)
  have h12 : m * (s1 * t2) ≤ b12 * (s1 * t2) :=
    mul_le_mul_of_nonneg_right (hm_le_m2.trans ((min_le_left _ _).trans (min_le_right _ _))) (mul_nonneg hs1_nn ht2_nn)
  have h13 : m * (s1 * t3) ≤ b13 * (s1 * t3) :=
    mul_le_mul_of_nonneg_right (hm_le_m2.trans ((min_le_right _ _).trans (min_le_left _ _))) (mul_nonneg hs1_nn ht3_nn)
  have h20 : m * (s2 * t0) ≤ b20 * (s2 * t0) :=
    mul_le_mul_of_nonneg_right (hm_le_m2.trans ((min_le_right _ _).trans (min_le_right _ _))) (mul_nonneg hs2_nn ht0_nn)
  have h21 : m * (s2 * t1) ≤ b21 * (s2 * t1) :=
    mul_le_mul_of_nonneg_right (hm_le_m3.trans ((min_le_left _ _).trans (min_le_left _ _))) (mul_nonneg hs2_nn ht1_nn)
  have h22 : m * (s2 * t2) ≤ b22 * (s2 * t2) :=
    mul_le_mul_of_nonneg_right (hm_le_m3.trans ((min_le_left _ _).trans (min_le_right _ _))) (mul_nonneg hs2_nn ht2_nn)
  have h23 : m * (s2 * t3) ≤ b23 * (s2 * t3) :=
    mul_le_mul_of_nonneg_right (hm_le_m3.trans ((min_le_right _ _).trans (min_le_left _ _))) (mul_nonneg hs2_nn ht3_nn)
  have h30 : m * (s3 * t0) ≤ b30 * (s3 * t0) :=
    mul_le_mul_of_nonneg_right (hm_le_m3.trans ((min_le_right _ _).trans (min_le_right _ _))) (mul_nonneg hs3_nn ht0_nn)
  have h31 : m * (s3 * t1) ≤ b31 * (s3 * t1) :=
    mul_le_mul_of_nonneg_right (hm_le_m4.trans ((min_le_left _ _).trans (min_le_left _ _))) (mul_nonneg hs3_nn ht1_nn)
  have h32 : m * (s3 * t2) ≤ b32 * (s3 * t2) :=
    mul_le_mul_of_nonneg_right (hm_le_m4.trans ((min_le_left _ _).trans (min_le_right _ _))) (mul_nonneg hs3_nn ht2_nn)
  have h33 : m * (s3 * t3) ≤ b33 * (s3 * t3) :=
    mul_le_mul_of_nonneg_right (hm_le_m4.trans (min_le_right _ _)) (mul_nonneg hs3_nn ht3_nn)
  let R : ℝ :=
    s0 * t1 + s0 * t2 + s0 * t3 +
    s1 * t0 + s1 * t1 + s1 * t2 + s1 * t3 +
    s2 * t0 + s2 * t1 + s2 * t2 + s2 * t3 +
    s3 * t0 + s3 * t1 + s3 * t2 + s3 * t3
  have hS_ge : b00 * (s0 * t0) + m * R ≤ S := by
    dsimp only [S, R]
    linarith
  have h9R_ge : 1 - s0 * t0 ≤ 9 * R := by
    have hsum1 :
        s0 * t0 + 3 * (s0 * t1) + 3 * (s0 * t2) + s0 * t3 +
        3 * (s1 * t0) + 9 * (s1 * t1) + 9 * (s1 * t2) + 3 * (s1 * t3) +
        3 * (s2 * t0) + 9 * (s2 * t1) + 9 * (s2 * t2) + 3 * (s2 * t3) +
        s3 * t0 + 3 * (s3 * t1) + 3 * (s3 * t2) + s3 * t3 = 1 := by
      dsimp only [s0, s1, s2, s3, t0, t1, t2, t3]
      ring
    have hdiff :
        9 * R - (1 - s0 * t0) =
        6 * (s0 * t1) + 6 * (s0 * t2) + 8 * (s0 * t3) +
        6 * (s1 * t0) + 6 * (s1 * t3) +
        6 * (s2 * t0) + 6 * (s2 * t3) +
        8 * (s3 * t0) + 6 * (s3 * t1) + 6 * (s3 * t2) + 8 * (s3 * t3) := by
      dsimp only [R]
      linarith
    have hnn_diff : 0 ≤ 9 * R - (1 - s0 * t0) := by
      rw [hdiff]
      have w01 := mul_nonneg hs0_nn ht1_nn
      have w02 := mul_nonneg hs0_nn ht2_nn
      have w03 := mul_nonneg hs0_nn ht3_nn
      have w10 := mul_nonneg hs1_nn ht0_nn
      have w13 := mul_nonneg hs1_nn ht3_nn
      have w20 := mul_nonneg hs2_nn ht0_nn
      have w23 := mul_nonneg hs2_nn ht3_nn
      have w30 := mul_nonneg hs3_nn ht0_nn
      have w31 := mul_nonneg hs3_nn ht1_nn
      have w32 := mul_nonneg hs3_nn ht2_nn
      have w33 := mul_nonneg hs3_nn ht3_nn
      linarith
    linarith
  have hs0_le1 : s0 ≤ 1 := pow_le_one₀ hs' (by linarith)
  have ht0_le1 : t0 ≤ 1 := pow_le_one₀ ht' (by linarith)
  have hs0t0_le1 : s0 * t0 ≤ 1 := by
    calc s0 * t0 ≤ 1 * 1 := mul_le_mul hs0_le1 ht0_le1 ht0_nn zero_le_one
      _ = 1 := one_mul 1
  have hS_lb : b00 * (s0 * t0) + (m / 9) * (1 - s0 * t0) ≤ S := by
    have hmR : (m / 9) * (1 - s0 * t0) ≤ m * R := by
      have : (m / 9) * (1 - s0 * t0) ≤ (m / 9) * (9 * R) :=
        mul_le_mul_of_nonneg_left h9R_ge (by linarith)
      linarith
    linarith
  have hterm1_nn : 0 ≤ b00 * (s0 * t0) := mul_nonneg hb00 (mul_nonneg hs0_nn ht0_nn)
  have hterm2_nn : 0 ≤ (m / 9) * (1 - s0 * t0) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, fun hzero => ?_⟩
  have hterm1_z : b00 * (s0 * t0) = 0 := by linarith
  have hterm2_z : (m / 9) * (1 - s0 * t0) = 0 := by linarith
  have hs0t0 : s0 * t0 = 1 := by
    have : 1 - s0 * t0 = 0 := (mul_eq_zero.mp hterm2_z).resolve_left (by linarith)
    linarith
  have hs_eq : s = 0 := by
    by_contra hne
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    have hs0_lt : s0 < 1 := pow_lt_one₀ hs' (by linarith) (by norm_num)
    have hprod_lt : s0 * t0 < 1 := by
      calc s0 * t0 ≤ s0 * 1 := mul_le_mul_of_nonneg_left ht0_le1 hs0_nn
        _ = s0 := mul_one s0
        _ < 1 := hs0_lt
    linarith
  have ht_eq : t = 0 := by
    by_contra hne
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
    have ht0_lt : t0 < 1 := pow_lt_one₀ ht' (by linarith) (by norm_num)
    have hprod_lt : s0 * t0 < 1 := by
      calc s0 * t0 ≤ 1 * t0 := mul_le_mul_of_nonneg_right hs0_le1 ht0_nn
        _ = t0 := one_mul t0
        _ < 1 := ht0_lt
    linarith
  have hb00_z : b00 = 0 := by rw [hs0t0, mul_one] at hterm1_z; exact hterm1_z
  exact ⟨hs_eq, ht_eq, hb00_z⟩

/-- Helper: strict positivity of `Q_bernstein` for `x > 0, y > 0, s, t ∈ [0, 1]`, with exact
equality characterization `(s = 0 ∧ t = 0 ∧ x = y)`. -/
lemma Q_poly_nonneg_and_eq {x y s t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Q_poly x y s t ∧ (Q_poly x y s t = 0 ↔ s = 0 ∧ t = 0 ∧ x = y) := by
  rw [Q_poly_eq_bernstein]
  have hB00 : 0 ≤ B00 x y := by unfold B00; positivity
  have hB01 : 0 < B01 x y := by unfold B01; positivity
  have hB02 : 0 < B02 x y := by unfold B02; positivity
  have hB03 : 0 < B03 x y := by unfold B03; positivity
  have hB10 : 0 < B01 y x := by unfold B01; positivity
  have hB11 : 0 < B11 x y := by unfold B11; positivity
  have hB12 : 0 < B12 x y := by unfold B12; positivity
  have hB13 : 0 < B13 x y := by unfold B13; positivity
  have hB20 : 0 < B02 y x := by unfold B02; positivity
  have hB21 : 0 < B12 y x := by unfold B12; positivity
  have hB22 : 0 < B22 x y := by unfold B22; positivity
  have hB23 : 0 < B23 x y := by unfold B23; positivity
  have hB30 : 0 < B03 y x := by unfold B03; positivity
  have hB31 : 0 < B13 y x := by unfold B13; positivity
  have hB32 : 0 < B23 y x := by unfold B23; positivity
  have hB33 : 0 < B33 x y := by unfold B33; positivity
  have ⟨hnn, heq⟩ := bernstein16_nonneg_and_eq hB00 hB01 hB02 hB03 hB10 hB11 hB12 hB13
    hB20 hB21 hB22 hB23 hB30 hB31 hB32 hB33 hs0 hs1 ht0 ht1
  refine ⟨hnn, ⟨fun hzero => ?_, ?_⟩⟩
  · have ⟨hs_z, ht_z, hB00_z⟩ := heq hzero
    unfold B00 at hB00_z
    have hsq0 : (x ^ 2 - y ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hB00_z).resolve_left (by positivity)
    have hdiff0 : (x - y) * (x + y) = 0 := by
      have := sq_eq_zero_iff.mp hsq0
      linarith [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring]
    have hsub0 : x - y = 0 := (mul_eq_zero.mp hdiff0).resolve_right (by linarith)
    exact ⟨hs_z, ht_z, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold Q_bernstein B00
    ring

/-- Helper: identify a boundary matrix `B ∈ Ω_3` with `B 2 2 = 0` from its four entries
`(a, b, c, d) = (B 0 0, B 0 1, B 1 0, B 1 1)`. -/
private lemma boundary_entries_order3 {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsDoublyStochastic B) (h22 : B 2 2 = 0) :
    B 0 0 + B 0 1 + B 1 0 + B 1 1 = 1 ∧
    B 0 2 = B 1 0 + B 1 1 ∧
    B 1 2 = B 0 0 + B 0 1 ∧
    B 2 0 = B 0 1 + B 1 1 ∧
    B 2 1 = B 0 0 + B 1 0 := by
  have hr0 : B 0 0 + B 0 1 + B 0 2 = 1 := by simpa [Fin.sum_univ_three] using hB.row_sum 0
  have hr1 : B 1 0 + B 1 1 + B 1 2 = 1 := by simpa [Fin.sum_univ_three] using hB.row_sum 1
  have hc0 : B 0 0 + B 1 0 + B 2 0 = 1 := by simpa [Fin.sum_univ_three] using hB.col_sum 0
  have hc1 : B 0 1 + B 1 1 + B 2 1 = 1 := by simpa [Fin.sum_univ_three] using hB.col_sum 1
  have hc2 : B 0 2 + B 1 2 + B 2 2 = 1 := by simpa [Fin.sum_univ_three] using hB.col_sum 2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Helper: the 4 boundary vertices `(1,0,0,0)`, `(0,1,0,0)`, `(0,0,1,0)`, `(0,0,0,1)` are
explicit permutation matrices. -/
private def pB_a : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def pB_b : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def pB_c : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
private def pB_d : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma boundary_eq_perm_or_midpoint {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsDoublyStochastic B) (h22 : B 2 2 = 0)
    (hcases :
      (B 0 0 = 1 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0) ∨
      (B 0 0 = 0 ∧ B 0 1 = 1 ∧ B 1 0 = 0 ∧ B 1 1 = 0) ∨
      (B 0 0 = 0 ∧ B 0 1 = 0 ∧ B 1 0 = 1 ∧ B 1 1 = 0) ∨
      (B 0 0 = 0 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 1) ∨
      (B 0 0 = 1 / 2 ∧ B 0 1 = 1 / 2 ∧ B 1 0 = 0 ∧ B 1 1 = 0) ∨
      (B 0 0 = 1 / 2 ∧ B 0 1 = 0 ∧ B 1 0 = 1 / 2 ∧ B 1 1 = 0) ∨
      (B 0 0 = 1 / 2 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 1 / 2) ∨
      (B 0 0 = 0 ∧ B 0 1 = 1 / 2 ∧ B 1 0 = 1 / 2 ∧ B 1 1 = 0) ∨
      (B 0 0 = 0 ∧ B 0 1 = 1 / 2 ∧ B 1 0 = 0 ∧ B 1 1 = 1 / 2) ∨
      (B 0 0 = 0 ∧ B 0 1 = 0 ∧ B 1 0 = 1 / 2 ∧ B 1 1 = 1 / 2)) :
    IsPermMatrix B ∨ ∃ P₁ P₂, IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧ P₁ ≠ P₂ ∧
      B = (1 / 2 : ℝ) • (P₁ + P₂) := by
  have ⟨_, h02, h12, h20, h21⟩ := boundary_entries_order3 hB h22
  have hne : ∀ σ₁ σ₂ : Equiv.Perm (Fin 3), σ₁ ≠ σ₂ → permMat σ₁ ≠ permMat σ₂ := by
    intro σ₁ σ₂ hne heq
    apply hne
    refine Equiv.ext fun i => ?_
    have h0 := congr_fun (congr_fun heq i) (σ₁ i)
    simp only [permMat, Matrix.of_apply, if_true] at h0
    by_contra hdiff
    have hne' : σ₂ i ≠ σ₁ i := Ne.symm hdiff
    rw [if_neg hne'] at h0
    norm_num at h0
  rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
      ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
      ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · left; refine ⟨pB_a, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pB_a, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22, ha, hb, hc, hd]
  · left; refine ⟨pB_b, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pB_b, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22, ha, hb, hc, hd]
  · left; refine ⟨pB_c, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pB_c, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22, ha, hb, hc, hd]
  · left; refine ⟨pB_d, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pB_d, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22, ha, hb, hc, hd]
  · right; refine ⟨permMat pB_a, permMat pB_b, ⟨pB_a, rfl⟩, ⟨pB_b, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_a, pB_b, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)
  · right; refine ⟨permMat pB_a, permMat pB_c, ⟨pB_a, rfl⟩, ⟨pB_c, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_a, pB_c, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)
  · right; refine ⟨permMat pB_a, permMat pB_d, ⟨pB_a, rfl⟩, ⟨pB_d, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_a, pB_d, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)
  · right; refine ⟨permMat pB_b, permMat pB_c, ⟨pB_b, rfl⟩, ⟨pB_c, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_b, pB_c, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)
  · right; refine ⟨permMat pB_b, permMat pB_d, ⟨pB_b, rfl⟩, ⟨pB_d, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_b, pB_d, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)
  · right; refine ⟨permMat pB_c, permMat pB_d, ⟨pB_c, rfl⟩, ⟨pB_d, rfl⟩, hne _ _ (by decide), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pB_c, pB_d, permMat, Equiv.swap_apply_def, h02, h12, h20, h21, h22,
        ha, hb, hc, hd]; try norm_num)

/-- Lemma L5(1): On any boundary face `B ∈ Ω_3` with `B 2 2 = 0`, `per(B) ≥ 1/4 > 2/9`. -/
lemma boundary_permanent_ge_quarter {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsDoublyStochastic B) (h22 : B 2 2 = 0) :
    (1 / 4 : ℝ) ≤ B.permanent := by
  have ⟨hsum, h02, h12, h20, h21⟩ := boundary_entries_order3 hB h22
  set a := B 0 0
  set b := B 0 1
  set c := B 1 0
  set d := B 1 1
  have ha : 0 ≤ a := hB.nonneg 0 0
  have hb : 0 ≤ b := hB.nonneg 0 1
  have hc : 0 ≤ c := hB.nonneg 1 0
  have hd : 0 ≤ d := hB.nonneg 1 1
  set x := a + d
  set y := b + c
  set u := a - d
  set v := b - c
  have hid : 4 * B.permanent = (x + y) ^ 3 + (3 * x + y) * u ^ 2 + (x + 3 * y) * v ^ 2 := by
    rw [permanent_fin3, h02, h12, h20, h21, h22]
    dsimp only [a, b, c, d, x, y, u, v]
    ring
  have hxy : x + y = 1 := by dsimp only [x, y]; linarith
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have h1 : 0 ≤ (3 * x + y) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (x + 3 * y) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [hxy, one_pow] at hid
  linarith

/-- Standalone polynomial identity for Lemma L5(3) (isolated to keep kernel checking fast). -/
private lemma boundary_64_identity (a b c d : ℝ) :
    let x := a + d
    let y := b + c
    let u := a - d
    let v := b - c
    let p := x ^ 2 - u ^ 2
    let q := y ^ 2 - v ^ 2
    let perB :=
      a * (d * 0 + (a + b) * (a + c)) +
      b * (c * 0 + (a + b) * (b + d)) +
      (c + d) * (c * (a + c) + d * (b + d))
    let m00 := a * a + b * b + (c + d) * (c + d)
    let m01 := a * c + b * d + (c + d) * (a + b)
    let m02 := a * (b + d) + b * (a + c) + (c + d) * 0
    let m11 := c * c + d * d + (a + b) * (a + b)
    let m12 := c * (b + d) + d * (a + c) + (a + b) * 0
    let m22 := (b + d) * (b + d) + (a + c) * (a + c) + 0 * 0
    let perBBT :=
      m00 * (m11 * m22 + m12 * m12) +
      m01 * (m01 * m22 + m12 * m02) +
      m02 * (m01 * m12 + m11 * m02)
    64 * ((x + y) ^ 3 * perB - perBBT) = E_poly x y p q + 96 * u * v * p * q := by
  dsimp only
  unfold E_poly
  ring

/-- Lemma L5(2): Exact boundary face positivity `per(B) ≥ per(B * Bᵀ)` on `B ∈ Ω_3` with
`B 2 2 = 0`, with complete equality characterization. -/
lemma boundary_contraction_order3 {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsDoublyStochastic B) (h22 : B 2 2 = 0) :
    (B * Bᵀ).permanent ≤ B.permanent ∧
      ((B * Bᵀ).permanent = B.permanent →
        IsPermMatrix B ∨ ∃ P₁ P₂, IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧ P₁ ≠ P₂ ∧
          B = (1 / 2 : ℝ) • (P₁ + P₂)) := by
  have ⟨hsum, h02, h12, h20, h21⟩ := boundary_entries_order3 hB h22
  set a := B 0 0
  set b := B 0 1
  set c := B 1 0
  set d := B 1 1
  have ha : 0 ≤ a := hB.nonneg 0 0
  have hb : 0 ≤ b := hB.nonneg 0 1
  have hc : 0 ≤ c := hB.nonneg 1 0
  have hd : 0 ≤ d := hB.nonneg 1 1
  set x := a + d
  set y := b + c
  set u := a - d
  set v := b - c
  set p := x ^ 2 - u ^ 2
  set q := y ^ 2 - v ^ 2
  have hxy : x + y = 1 := by dsimp only [x, y]; linarith
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hp_eq : p = 4 * a * d := by dsimp only [p, x, u]; ring
  have hq_eq : q = 4 * b * c := by dsimp only [q, y, v]; ring
  have hp0 : 0 ≤ p := by rw [hp_eq]; positivity
  have hq0 : 0 ≤ q := by rw [hq_eq]; positivity
  have hp_le : p ≤ x ^ 2 := by dsimp only [p]; linarith [sq_nonneg u]
  have hq_le : q ≤ y ^ 2 := by dsimp only [q]; linarith [sq_nonneg v]
  -- Exact identity `64 * (per(B) - per(B * Bᵀ)) = E_poly x y p q + 96 * u * v * p * q`.
  have h64 :
      64 * ((x + y) ^ 3 * B.permanent - (B * Bᵀ).permanent) =
      E_poly x y p q + 96 * u * v * p * q := by
    have hperB : B.permanent =
        a * (d * 0 + (a + b) * (a + c)) +
        b * (c * 0 + (a + b) * (b + d)) +
        (c + d) * (c * (a + c) + d * (b + d)) := by
      rw [permanent_fin3, h02, h12, h20, h21, h22]
    have hperBBT : (B * Bᵀ).permanent =
        (a * a + b * b + (c + d) * (c + d)) *
          ((c * c + d * d + (a + b) * (a + b)) * ((b + d) * (b + d) + (a + c) * (a + c) + 0 * 0) +
           (c * (b + d) + d * (a + c) + (a + b) * 0) * (c * (b + d) + d * (a + c) + (a + b) * 0)) +
        (a * c + b * d + (c + d) * (a + b)) *
          ((a * c + b * d + (c + d) * (a + b)) * ((b + d) * (b + d) + (a + c) * (a + c) + 0 * 0) +
           (c * (b + d) + d * (a + c) + (a + b) * 0) * (a * (b + d) + b * (a + c) + (c + d) * 0)) +
        (a * (b + d) + b * (a + c) + (c + d) * 0) *
          ((a * c + b * d + (c + d) * (a + b)) * (c * (b + d) + d * (a + c) + (a + b) * 0) +
           (c * c + d * d + (a + b) * (a + b)) * (a * (b + d) + b * (a + c) + (c + d) * 0)) := by
      rw [permanent_fin3]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      rw [h02, h12, h20, h21, h22]
      dsimp only [a, b, c, d]
      ring
    rw [hperB, hperBBT]
    exact boundary_64_identity a b c d
  rw [hxy, one_pow, one_mul] at h64
  -- Case split on `x = 0`, `y = 0`, or `x > 0 ∧ y > 0`.
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · -- Case 1a: `x = 0`, so `a = d = u = p = 0`, `y = 1`.
    have ha0 : a = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hu0 : u = 0 := by dsimp only [u]; linarith
    have hp0' : p = 0 := by rw [hp_eq, ha0]; ring
    have hy1 : y = 1 := by linarith
    have hfac : 64 * (B.permanent - (B * Bᵀ).permanent) = 12 * q * (1 - q) * (4 - q) := by
      rw [h64, ← hx0, hy1, hu0, hp0']
      unfold E_poly
      ring
    have hq1 : q ≤ 1 := by rw [hy1] at hq_le; linarith
    have hnn : 0 ≤ 12 * q * (1 - q) * (4 - q) := by
      have h1 : 0 ≤ 1 - q := by linarith
      have h2 : 0 ≤ 4 - q := by linarith
      positivity
    refine ⟨by linarith, fun heq => ?_⟩
    have hprod0 : q * (1 - q) * (4 - q) = 0 := by linarith
    have h4ne : 4 - q ≠ 0 := by linarith
    have hq01 : q = 0 ∨ q = 1 := by
      rcases mul_eq_zero.mp hprod0 with h12' | h3
      · rcases mul_eq_zero.mp h12' with hq' | h1q
        · left; exact hq'
        · right; linarith
      · exact (h4ne h3).elim
    apply boundary_eq_perm_or_midpoint hB h22
    rcases hq01 with hq' | hq'
    · have hbc : b * c = 0 := by linarith [hq_eq]
      rcases mul_eq_zero.mp hbc with hb0 | hc0
      · right; right; left; exact ⟨ha0, hb0, by linarith, hd0⟩
      · right; left; exact ⟨ha0, by linarith, hc0, hd0⟩
    · have hbc : (b - c) ^ 2 = 0 := by
        calc (b - c) ^ 2 = y ^ 2 - q := by rw [hq_eq]; dsimp only [y]; ring
          _ = 0 := by rw [hy1, hq']; norm_num
      have hbeq : b = c := sub_eq_zero.mp (sq_eq_zero_iff.mp hbc)
      right; right; right; right; right; right; right; left
      exact ⟨ha0, by linarith, by linarith, hd0⟩
  · rcases eq_or_lt_of_le hy with hy0 | hypos
    · -- Case 1b: `y = 0`, so `b = c = v = q = 0`, `x = 1`.
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have hv0 : v = 0 := by dsimp only [v]; linarith
      have hq0' : q = 0 := by rw [hq_eq, hb0]; ring
      have hx1 : x = 1 := by linarith
      have hfac : 64 * (B.permanent - (B * Bᵀ).permanent) = 12 * p * (1 - p) * (4 - p) := by
        rw [h64, ← hy0, hx1, hv0, hq0']
        unfold E_poly
        ring
      have hp1 : p ≤ 1 := by rw [hx1] at hp_le; linarith
      have hnn : 0 ≤ 12 * p * (1 - p) * (4 - p) := by
        have h1 : 0 ≤ 1 - p := by linarith
        have h2 : 0 ≤ 4 - p := by linarith
        positivity
      refine ⟨by linarith, fun heq => ?_⟩
      have hprod0 : p * (1 - p) * (4 - p) = 0 := by linarith
      have h4ne : 4 - p ≠ 0 := by linarith
      have hp01 : p = 0 ∨ p = 1 := by
        rcases mul_eq_zero.mp hprod0 with h12' | h3
        · rcases mul_eq_zero.mp h12' with hp' | h1p
          · left; exact hp'
          · right; linarith
        · exact (h4ne h3).elim
      apply boundary_eq_perm_or_midpoint hB h22
      rcases hp01 with hp' | hp'
      · have had : a * d = 0 := by linarith [hp_eq]
        rcases mul_eq_zero.mp had with ha0 | hd0
        · right; right; right; left; exact ⟨ha0, hb0, hc0, by linarith⟩
        · left; exact ⟨by linarith, hb0, hc0, hd0⟩
      · have had : (a - d) ^ 2 = 0 := by
          calc (a - d) ^ 2 = x ^ 2 - p := by rw [hp_eq]; dsimp only [x]; ring
            _ = 0 := by rw [hx1, hp']; norm_num
        have haeq : a = d := sub_eq_zero.mp (sq_eq_zero_iff.mp had)
        right; right; right; right; right; right; left
        exact ⟨by linarith, hb0, hc0, by linarith⟩
    · -- Case 2: `x > 0` and `y > 0`.
      set s := p / x ^ 2
      set t := q / y ^ 2
      have hs0 : 0 ≤ s := div_nonneg hp0 (sq_nonneg x)
      have hs1 : s ≤ 1 := (div_le_one (pow_pos hxpos 2)).mpr hp_le
      have ht0 : 0 ≤ t := div_nonneg hq0 (sq_nonneg y)
      have ht1 : t ≤ 1 := (div_le_one (pow_pos hypos 2)).mpr hq_le
      have hp_sx : p = s * x ^ 2 := by
        dsimp only [s]; field_simp [hxpos.ne']
      have hq_ty : q = t * y ^ 2 := by
        dsimp only [t]; field_simp [hypos.ne']
      have hu2 : u ^ 2 = x ^ 2 * (1 - s) := by
        have hp_def : p = x ^ 2 - u ^ 2 := rfl
        calc u ^ 2 = x ^ 2 - p := by linarith [hp_def]
          _ = x ^ 2 - s * x ^ 2 := by rw [hp_sx]
          _ = x ^ 2 * (1 - s) := by ring
      have hv2 : v ^ 2 = y ^ 2 * (1 - t) := by
        have hq_def : q = y ^ 2 - v ^ 2 := rfl
        calc v ^ 2 = y ^ 2 - q := by linarith [hq_def]
          _ = y ^ 2 - t * y ^ 2 := by rw [hq_ty]
          _ = y ^ 2 * (1 - t) := by ring
      -- Elementary AM-GM bound without square roots: `-x * y * (1 - (s + t)/2) ≤ u * v`.
      have hamgm : -(x * y * (1 - (s + t) / 2)) ≤ u * v := by
        have hM_nn : 0 ≤ x * y * (1 - (s + t) / 2) :=
          mul_nonneg (mul_nonneg hxpos.le hypos.le) (by linarith)
        have hsq_diff : (x * y * (1 - (s + t) / 2)) ^ 2 - (u * v) ^ 2 =
            x ^ 2 * y ^ 2 * ((s - t) / 2) ^ 2 := by
          rw [mul_pow u v 2, hu2, hv2]
          ring
        have hsq_le : (u * v) ^ 2 ≤ (x * y * (1 - (s + t) / 2)) ^ 2 := by
          have hrhs_nn : 0 ≤ x ^ 2 * y ^ 2 * ((s - t) / 2) ^ 2 := by positivity
          linarith
        have habs : |u * v| ≤ x * y * (1 - (s + t) / 2) :=
          abs_le_of_sq_le_sq hsq_le hM_nn
        exact (abs_le.mp habs).1
      have hQ_le : Q_poly x y s t ≤ 64 * (B.permanent - (B * Bᵀ).permanent) := by
        rw [h64]
        unfold Q_poly
        rw [← hp_sx, ← hq_ty]
        have hpq_nn : 0 ≤ 96 * p * q := by positivity
        have h96 : -(96 * x ^ 3 * y ^ 3 * s * t * (1 - (s + t) / 2)) ≤ 96 * u * v * p * q := by
          have h1 : 96 * p * q * (-(x * y * (1 - (s + t) / 2))) ≤ 96 * p * q * (u * v) :=
            mul_le_mul_of_nonneg_left hamgm hpq_nn
          have h2 : 96 * p * q * (-(x * y * (1 - (s + t) / 2))) =
              -(96 * x ^ 3 * y ^ 3 * s * t * (1 - (s + t) / 2)) := by
            rw [hp_sx, hq_ty]; ring
          linarith
        linarith
      have ⟨hQ_nn, hQ_eq⟩ := Q_poly_nonneg_and_eq hxpos hypos hs0 hs1 ht0 ht1
      refine ⟨by linarith, fun heq => ?_⟩
      have hQ0 : Q_poly x y s t = 0 := by linarith
      have ⟨hs_z, ht_z, hxy_eq⟩ := hQ_eq.mp hQ0
      have hx_half : x = 1 / 2 := by linarith
      have hy_half : y = 1 / 2 := by linarith
      have had0 : a * d = 0 := by
        have : p = 0 := by rw [hp_sx, hs_z]; ring
        linarith [hp_eq]
      have hbc0 : b * c = 0 := by
        have : q = 0 := by rw [hq_ty, ht_z]; ring
        linarith [hq_eq]
      apply boundary_eq_perm_or_midpoint hB h22
      rcases mul_eq_zero.mp had0 with ha0 | hd0 <;> rcases mul_eq_zero.mp hbc0 with hb0 | hc0
      · right; right; right; right; right; right; right; right; right
        exact ⟨ha0, hb0, by linarith, by linarith⟩
      · right; right; right; right; right; right; right; right; left
        exact ⟨ha0, by linarith, hc0, by linarith⟩
      · right; right; right; right; right; left
        exact ⟨by linarith, hb0, by linarith, hd0⟩
      · right; right; right; right; left
        exact ⟨by linarith, by linarith, hc0, hd0⟩

/-! ## Section 4: Theorem T4 — Complete Zero-Computer Resolution on All of `Ω_3` -/

/-- Helper: every `A ∈ Ω_3 \ {J_mat 3}` is permutation-equivalent to a ray point
`(1 - t) • J_3 + t • B` with `t ∈ (0, 1]`, `B ∈ Ω_3`, and `B 2 2 = 0`. -/
private lemma exists_boundary_ray_order3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsDoublyStochastic A) (hAne : A ≠ J_mat 3) :
    ∃ (σ τ : Equiv.Perm (Fin 3)) (t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      0 < t ∧ t ≤ 1 ∧ IsDoublyStochastic B ∧ B 2 2 = 0 ∧
      A.submatrix σ τ = (1 - t) • J_mat 3 + t • B := by
  have hne : (Finset.univ : Finset (Fin 3 × Fin 3)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun p : Fin 3 × Fin 3 => A p.1 p.2) hne
  set m := A i₀ j₀
  have hm_nn : 0 ≤ m := hA.nonneg i₀ j₀
  have hm_lt : m < 1 / 3 := by
    by_contra hge
    push Not at hge
    have hall_ge : ∀ i j : Fin 3, (1 / 3 : ℝ) ≤ A i j :=
      fun i j => hge.trans (hmin (i, j) (Finset.mem_univ _))
    apply hAne
    ext i j
    simp only [J_mat_apply, Nat.cast_ofNat]
    have hrow : A i 0 + A i 1 + A i 2 = 1 := by simpa [Fin.sum_univ_three] using hA.row_sum i
    have h0 : A i 0 = 1 / 3 := by linarith [hall_ge i 0, hall_ge i 1, hall_ge i 2]
    have h1 : A i 1 = 1 / 3 := by linarith [hall_ge i 0, hall_ge i 1, hall_ge i 2]
    have h2 : A i 2 = 1 / 3 := by linarith [hall_ge i 0, hall_ge i 1, hall_ge i 2]
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap j₀ 2
  set A' := A.submatrix σ τ
  have hA' : IsDoublyStochastic A' := hA.submatrix_perm σ τ
  have hA'22 : A' 2 2 = m := by simp [A', σ, τ, m]
  have hA'_ge : ∀ i j : Fin 3, m ≤ A' i j := fun i j => hmin (σ i, τ j) (Finset.mem_univ _)
  set t : ℝ := 1 - 3 * m
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  set B : Matrix (Fin 3) (Fin 3) ℝ := (1 / t) • (A' - (1 - t) • J_mat 3)
  have hB : IsDoublyStochastic B := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [B, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, J_mat_apply, Nat.cast_ofNat]
      have h1 : (1 - t) * (1 / 3 : ℝ) = m := by dsimp only [t]; ring
      rw [h1]
      exact mul_nonneg (by positivity) (by linarith [hA'_ge i j])
    · simp only [B, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hA'.row_sum, (J_mat_isDoublyStochastic (n := 3) (by norm_num)).row_sum,
        mul_one]
      field_simp [ht0.ne']
      ring
    · simp only [B, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hA'.col_sum, (J_mat_isDoublyStochastic (n := 3) (by norm_num)).col_sum,
        mul_one]
      field_simp [ht0.ne']
      ring
  have hB22 : B 2 2 = 0 := by
    simp only [B, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, J_mat_apply, Nat.cast_ofNat,
      hA'22]
    dsimp only [t]
    ring
  have hray : A' = (1 - t) • J_mat 3 + t • B := by
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [ht0.ne']
    ring
  exact ⟨σ, τ, t, B, ht0, ht1, hB, hB22, hray⟩

/-- Theorem T4(1): Self-contained Van der Waerden theorem at `n = 3`:
for every `A ∈ Ω_3`, `2 / 9 ≤ per(A)`, with equality iff `A = J_mat 3`. -/
theorem vanDerWaerden_order3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsDoublyStochastic A) :
    (2 / 9 : ℝ) ≤ A.permanent ∧ (A.permanent = 2 / 9 ↔ A = J_mat 3) := by
  by_cases hAJ : A = J_mat 3
  · subst hAJ
    have hp : (J_mat 3).permanent = 2 / 9 := by rw [J_mat_permanent, d_n_three]
    exact ⟨hp.ge, ⟨fun _ => rfl, fun _ => hp⟩⟩
  · obtain ⟨σ, τ, t, B, ht0, ht1, hB, hB22, hray⟩ := exists_boundary_ray_order3 hA hAJ
    have hBne : B ≠ J_mat 3 := by
      intro hEq
      have h0 : B 2 2 = 1 / 3 := by rw [hEq]; norm_num [J_mat]
      linarith
    set X₀ := B - J_mat 3
    have hXrow : ∀ i : Fin 3, ∑ j : Fin 3, X₀ i j = 0 := hB.sub_J_mat_row_sum (by norm_num)
    have hXcol : ∀ j : Fin 3, ∑ i : Fin 3, X₀ i j = 0 := hB.sub_J_mat_col_sum (by norm_num)
    have hA'_eq : A.submatrix σ τ = J_mat 3 + t • X₀ := by
      rw [hray]
      ext i j; simp only [X₀, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hB_eq : B = J_mat 3 + X₀ := by ext i j; simp [X₀]
    have hperB : B.permanent = 2 / 9 + (1 / 6) * frobNormSq X₀ + (2 / 3) * cubeSum X₀ := by
      rw [hB_eq]; exact permanent_J3_add X₀ hXrow hXcol
    have hfrob_smul : frobNormSq (t • X₀) = t ^ 2 * frobNormSq X₀ := by
      unfold frobNormSq; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hcube_smul : cubeSum (t • X₀) = t ^ 3 * cubeSum X₀ := by
      unfold cubeSum; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hperA : A.permanent =
        2 / 9 + (1 / 6) * (t ^ 2 * frobNormSq X₀) + (2 / 3) * (t ^ 3 * cubeSum X₀) := by
      rw [← permanent_submatrix_perm A σ τ, hA'_eq,
        permanent_J3_add (t • X₀)
          (fun i => by simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hXrow, mul_zero])
          (fun j => by simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hXcol, mul_zero]),
        hfrob_smul, hcube_smul]
    have hcomb :
        9 * A.permanent - 2 =
        t ^ 2 * ((1 - t) * ((3 / 2 : ℝ) * frobNormSq X₀) + t * (9 * B.permanent - 2)) := by
      rw [hperA, hperB]; ring
    have hX0_pos : 0 < frobNormSq X₀ :=
      lt_of_le_of_ne (frobNormSq_nonneg X₀)
        (fun h => hBne ((frobNormSq_sub_J_mat_eq_zero_iff B).mp h.symm))
    have hB_lb : 1 / 4 ≤ B.permanent := boundary_permanent_ge_quarter hB hB22
    have hpos : 0 < t ^ 2 * ((1 - t) * ((3 / 2 : ℝ) * frobNormSq X₀) + t * (9 * B.permanent - 2)) := by
      have h1 : 0 ≤ (1 - t) * ((3 / 2 : ℝ) * frobNormSq X₀) :=
        mul_nonneg (by linarith) (by positivity)
      have h2 : 0 < t * (9 * B.permanent - 2) := mul_pos ht0 (by linarith)
      exact mul_pos (pow_pos ht0 2) (by linarith)
    have hgt : (2 / 9 : ℝ) < A.permanent := by linarith
    exact ⟨hgt.le, ⟨fun heq => (hgt.ne' heq).elim, fun h => (hAJ h).elim⟩⟩

/-- Theorem T4(2): Complete all-`Ω_3` contraction `per(A * Aᵀ) ≤ per(A)` with exact 22-matrix
equality characterization. -/
theorem permanent_contraction_order3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsDoublyStochastic A) :
    (A * Aᵀ).permanent ≤ A.permanent ∧
      ((A * Aᵀ).permanent = A.permanent ↔
        A = J_mat 3 ∨ IsPermMatrix A ∨
          ∃ P₁ P₂, IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧ P₁ ≠ P₂ ∧
            A = (1 / 2 : ℝ) • (P₁ + P₂)) := by
  -- Reverse direction: verify equality at all 22 matrices.
  have hrev :
      (A = J_mat 3 ∨ IsPermMatrix A ∨
        ∃ P₁ P₂, IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧ P₁ ≠ P₂ ∧
          A = (1 / 2 : ℝ) • (P₁ + P₂)) →
      (A * Aᵀ).permanent = A.permanent := by
    rintro (rfl | ⟨σ, rfl⟩ | ⟨P₁, P₂, ⟨σ₁, rfl⟩, ⟨σ₂, rfl⟩, _, rfl⟩)
    · rw [J_mat_transpose, J_mat_mul_self (by norm_num)]
    · rw [permMat_mul_transpose, Matrix.permanent_one, permMat_permanent]
    · exact permMat_midpoint_eq_order3 σ₁ σ₂
  by_cases hAJ : A = J_mat 3
  · refine ⟨(hrev (Or.inl hAJ)).le, ⟨fun _ => Or.inl hAJ, hrev⟩⟩
  · obtain ⟨σ, τ, t, B, ht0, ht1, hB, hB22, hray⟩ := exists_boundary_ray_order3 hA hAJ
    have hBne : B ≠ J_mat 3 := by
      intro hEq
      have h0 : B 2 2 = 1 / 3 := by rw [hEq]; norm_num [J_mat]
      linarith
    have ⟨hB_le, hB_eq⟩ := boundary_contraction_order3 hB hB22
    rcases lt_or_eq_of_le ht1 with ht_lt | ht_eq
    · -- Strictly interior ray point `t ∈ (0, 1)`: strict contraction `per(A * Aᵀ) < per(A)`.
      have hconc := ray_gap_strict_concave_order3 B hB hBne ht0 ht_lt
      dsimp only at hconc
      rw [← hray] at hconc
      rw [permanent_submatrix_perm, permanent_mul_transpose_submatrix_perm] at hconc
      have hX0_pos : 0 < frobNormSq (B - J_mat 3) :=
        lt_of_le_of_ne (frobNormSq_nonneg _)
          (fun h => hBne ((frobNormSq_sub_J_mat_eq_zero_iff B).mp h.symm))
      have hlhs_pos :
          0 < (1 - t) * ((3 / 2 : ℝ) * frobNormSq (B - J_mat 3)) +
            t * (9 * (B.permanent - (B * Bᵀ).permanent)) := by
        have h1 : 0 < (1 - t) * ((3 / 2 : ℝ) * frobNormSq (B - J_mat 3)) :=
          mul_pos (by linarith) (by positivity)
        have h2 : 0 ≤ t * (9 * (B.permanent - (B * Bᵀ).permanent)) :=
          mul_nonneg ht0.le (by linarith)
        linarith
      have hdiv_pos : 0 < 9 * (A.permanent - (A * Aᵀ).permanent) / t ^ 2 :=
        lt_trans hlhs_pos hconc
      have hlt : (A * Aᵀ).permanent < A.permanent := by
        have hnum : 0 < 9 * (A.permanent - (A * Aᵀ).permanent) := by
          have := (div_pos_iff_of_pos_right (pow_pos ht0 2)).mp hdiv_pos
          exact this
        linarith
      exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, fun h => (hlt.ne (hrev h)).elim⟩⟩
    · -- Boundary point `t = 1`: `A.submatrix σ τ = B`.
      have hA'B : A.submatrix σ τ = B := by
        rw [hray, ht_eq]
        ext i j; simp
      have hle : (A * Aᵀ).permanent ≤ A.permanent := by
        rw [← permanent_submatrix_perm A σ τ, ← permanent_mul_transpose_submatrix_perm A σ τ, hA'B]
        exact hB_le
      refine ⟨hle, ⟨fun heq => ?_, hrev⟩⟩
      have hBeq : (B * Bᵀ).permanent = B.permanent := by
        rw [← hA'B, permanent_submatrix_perm, permanent_mul_transpose_submatrix_perm]
        exact heq
      rcases hB_eq hBeq with hP | ⟨P₁, P₂, hP₁, hP₂, hPne, hmid⟩
      · right; left
        rw [← hA'B] at hP
        exact (isPermMatrix_submatrix_iff σ τ).mp hP
      · right; right
        refine ⟨P₁.submatrix σ.symm τ.symm, P₂.submatrix σ.symm τ.symm,
          isPermMatrix_submatrix hP₁ _ _, isPermMatrix_submatrix hP₂ _ _, ?_, ?_⟩
        · intro heq'
          apply hPne
          ext i j
          have := congr_fun (congr_fun heq' (σ i)) (τ j)
          simpa [Matrix.submatrix_apply] using this
        · ext i j
          have h1 := congr_fun (congr_fun hA'B (σ.symm i)) (τ.symm j)
          have h2 := congr_fun (congr_fun hmid (σ.symm i)) (τ.symm j)
          simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Equiv.apply_symm_apply] at h1 h2 ⊢
          rw [h1, h2]

/-- Theorem T4(3): Complete single-term Gyires inequality `𝒢_3` on all of `Ω_3`
with exact equality iff `A = J_mat 3`. -/
theorem gyires_single_term_order3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsDoublyStochastic A) :
    gyiresSingleTerm A ∧ (d_n 3 * (A * Aᵀ).permanent = A.permanent ^ 2 ↔ A = J_mat 3) := by
  have ⟨hVdW, hVdW_eq⟩ := vanDerWaerden_order3 A hA
  have ⟨hcontr, _⟩ := permanent_contraction_order3 A hA
  by_cases hAJ : A = J_mat 3
  · subst hAJ
    exact ⟨(gyiresSingleTerm_J_mat_eq (by norm_num)).le,
      ⟨fun _ => rfl, fun _ => gyiresSingleTerm_J_mat_eq (by norm_num)⟩⟩
  · have hstrict_vdw : (2 / 9 : ℝ) < A.permanent :=
      lt_of_le_of_ne hVdW (fun h => hAJ (hVdW_eq.mp h.symm))
    have hlt : d_n 3 * (A * Aᵀ).permanent < A.permanent ^ 2 := by
      rw [d_n_three]
      nlinarith
    exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, fun h => (hAJ h).elim⟩⟩

/-- Theorem T4(3) (Gyires Conjecture 20 at `n = 3`): Complete 3-term Gyires Conjecture 20 on all
of `Ω_3` with exact equality iff `A = J_mat 3`. -/
theorem gyires_conjecture20_order3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsDoublyStochastic A) :
    gyiresConj20 A ∧
      (d_n 3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) =
        4 * A.permanent ^ 2 ↔ A = J_mat 3) :=
  gyiresConj20_with_eq_of_singleTerm (by norm_num)
    (gyires_single_term_order3 A hA).1
    (gyires_single_term_order3 Aᵀ hA.transpose).1
    (gyires_single_term_order3 A hA).2

/-- Theorem T2 unconditional corollary at `n = 3` (re-confirming `per(A * Aᵀ) ≤ per(A)` via
`vanDerWaerden_order3`). -/
theorem gyiresSingleTerm_of_perm_equiv_posSemidef_order3
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsDoublyStochastic A)
    (σ τ : Equiv.Perm (Fin 3)) (hPSD : (A.submatrix σ τ).PosSemidef) :
    gyiresSingleTerm A :=
  gyiresSingleTerm_of_perm_equiv_posSemidef_of_vdw hA σ τ hPSD
    (by rw [d_n_three]; exact (vanDerWaerden_order3 A hA).1)

end GyiresConjecture20
