import Conjectures.CholletOrder10.SmallEntry10
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

/-!
# Analytic Foundation for Chollet's Permanent Conjecture Through Order `n = 10`

This module formalizes the exact matrix-analytic pillars directly over Mathlib's
`Matrix.PosSemidef`, `Matrix.permanent`, and `Matrix.hadamard`:
1. **Gram Permanent Identity** (`card_perm_mul_permanent_conjTranspose_mul_self`):
   `|S_n| * per(Uᴴ * U) = ∑ f, ‖gramSymSum U f‖²`, giving immediate elementary proofs of:
   - `PosSemidef.permanent_im_eq_zero` and `PosSemidef.permanent_re_nonneg`,
   - **Loewner monotonicity** (`PosSemidef.permanent_add_ge`).
2. **Self-Conjugate Cauchy–Schwarz Reduction** (`chollet_of_self_conj`) and
   **Correlation Matrix Normalization** (`chollet_self_conj_of_corr`,
   `IsCorrMatrix.exists_max_offdiag_normalized`).
3. **Lieb's Permanental Inequality (1966)** (`permanent_fromBlocks_ge_mul`,
   `lieb_partition`): exact algebraic sum-of-squares proof for arbitrary PSD diagonal
   blocks `A, D` and arbitrary off-diagonal block `B`, plus multi-block induction.
4. **Okumura's Traceless Cubic SOS Lemma** (`okumura_cubic_n10`, `trace_pow_le_rho_n10`)
   for `10 × 10` real symmetric traceless matrices.
5. **General Sylvester's Criterion & Tridiagonal Minor Recurrence**
   (`sylvester_posDef_of_leading_minors_pos`, `det_tridiagMatrix`,
   `tridiag_posDef_of_minors_pos`, `PosSemidef.real_to_complex_quadForm_nonneg`).
-/

namespace CholletOrder10.AnalyticBase

open Matrix Finset BigOperators
open scoped Matrix ComplexOrder MatrixOrder

/-! ### Helper lemmas on `ℂ` and `Matrix.PosSemidef` -/

lemma mul_star_eq_normSq (z : ℂ) : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma star_mul_eq_normSq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_normSq]

lemma normSq_eq_norm_sq (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm]

lemma exists_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∃ U : Matrix n n ℂ, A = Uᴴ * U := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨U, by simpa [Matrix.star_eq_conjTranspose] using hU⟩

/-! ### Part 1: Elementary Gram-Permanent Identity, Positivity, and Loewner Monotonicity -/

/-- Symmetrized Gram amplitude `S(U, f) = ∑ τ ∈ S_r, ∏ i, U (f (τ i)) i`. -/
def gramSymSum {m r : Type*} [Fintype r] [DecidableEq r]
    (U : Matrix m r ℂ) (f : r → m) : ℂ :=
  ∑ τ : Equiv.Perm r, ∏ i : r, U (f (τ i)) i

/-- Fundamental rectangular Gram-permanent compound identity:
for `U, V : Matrix m r ℂ`,
`|S_r| * ∑ π ∈ S_r, ∏ i, (Uᴴ * V) (π i) i = ∑ f : r → m, star (gramSymSum U f) * gramSymSum V f`. -/
theorem card_perm_mul_sum_perm_conjTranspose_mul {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq r]
    (U V : Matrix m r ℂ) :
    (Fintype.card (Equiv.Perm r) : ℂ) *
      (∑ π : Equiv.Perm r, ∏ i : r, (Uᴴ * V) (π i) i) =
    ∑ f : r → m, star (gramSymSum U f) * gramSymSum V f := by
  symm
  have h1 :
      ∑ f : r → m, star (gramSymSum U f) * gramSymSum V f =
      ∑ τ : Equiv.Perm r, ∑ η : Equiv.Perm r, ∑ f : r → m,
        (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) := by
    calc
      ∑ f : r → m, star (gramSymSum U f) * gramSymSum V f
        = ∑ f : r → m, ∑ η : Equiv.Perm r, ∑ τ : Equiv.Perm r,
            (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [gramSymSum, gramSymSum, star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun η _ => ?_
              rw [star_prod, Finset.mul_sum]
      _ = ∑ η : Equiv.Perm r, ∑ f : r → m, ∑ τ : Equiv.Perm r,
            (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) := Finset.sum_comm
      _ = ∑ η : Equiv.Perm r, ∑ τ : Equiv.Perm r, ∑ f : r → m,
            (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) := by
              refine Finset.sum_congr rfl fun η _ => Finset.sum_comm
      _ = ∑ τ : Equiv.Perm r, ∑ η : Equiv.Perm r, ∑ f : r → m,
            (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) := Finset.sum_comm
  rw [h1]
  have hinner (τ : Equiv.Perm r) :
      ∑ η : Equiv.Perm r, ∑ f : r → m,
        (∏ i : r, star (U (f (η i)) i)) * (∏ i : r, V (f (τ i)) i) =
      ∑ π : Equiv.Perm r, ∏ i : r, (Uᴴ * V) (π i) i := by
    let ePerm : Equiv.Perm r ≃ Equiv.Perm r :=
      (Equiv.inv (Equiv.Perm r)).trans (Equiv.mulLeft τ)
    rw [← Fintype.sum_equiv ePerm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hePerm : ePerm π = τ * π⁻¹ := rfl
    simp only [hePerm]
    let eFun : (r → m) ≃ (r → m) :=
      { toFun := fun f i => f (τ i)
        invFun := fun g i => g (τ.symm i)
        left_inv := fun f => funext fun i => by simp
        right_inv := fun g => funext fun i => by simp }
    calc
      ∑ f : r → m, (∏ i : r, star (U (f ((τ * π⁻¹) i)) i)) * (∏ i : r, V (f (τ i)) i)
        = ∑ f : r → m, ∏ i : r, (star (U (f (τ i)) (π i)) * V (f (τ i)) i) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            have hp : ∏ i : r, star (U (f ((τ * π⁻¹) i)) i) =
                ∏ i : r, star (U (f (τ i)) (π i)) := by
              refine Fintype.prod_equiv π.symm _ _ fun i => ?_
              simp [Equiv.Perm.mul_apply]
            rw [hp, ← Finset.prod_mul_distrib]
      _ = ∑ g : r → m, ∏ i : r, (star (U (g i) (π i)) * V (g i) i) :=
            Fintype.sum_equiv eFun _ _ (fun _ => rfl)
      _ = ∏ i : r, ∑ k : m, star (U k (π i)) * V k i :=
            (Fintype.prod_sum (fun i k => star (U k (π i)) * V k i)).symm
      _ = ∏ i : r, (Uᴴ * V) (π i) i := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Square Gram permanent identity:
`|S_n| * per(Uᴴ * U) = ∑ f : n → m, ‖gramSymSum U f‖²`. -/
theorem card_perm_mul_permanent_conjTranspose_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ) :
    (Fintype.card (Equiv.Perm n) : ℂ) * (Uᴴ * U).permanent =
      ∑ f : n → m, ((Complex.normSq (gramSymSum U f) : ℝ) : ℂ) := by
  rw [Matrix.permanent, card_perm_mul_sum_perm_conjTranspose_mul]
  refine Finset.sum_congr rfl fun f _ => star_mul_eq_normSq _

theorem permanent_conjTranspose_mul_self_im {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ) :
    ((Uᴴ * U).permanent).im = 0 := by
  have h := congr_arg Complex.im (card_perm_mul_permanent_conjTranspose_mul_self U)
  have hcard : (Fintype.card (Equiv.Perm n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hcard

theorem permanent_conjTranspose_mul_self_re_eq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ) :
    ((Uᴴ * U).permanent).re =
      (∑ f : n → m, Complex.normSq (gramSymSum U f)) / (Fintype.card (Equiv.Perm n) : ℝ) := by
  have h := congr_arg Complex.re (card_perm_mul_permanent_conjTranspose_mul_self U)
  have hcard : (Fintype.card (Equiv.Perm n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.ofReal_re] at h
  exact eq_div_of_mul_eq hcard (by linarith)

theorem _root_.Matrix.PosSemidef.permanent_im_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : (A.permanent).im = 0 := by
  obtain ⟨U, rfl⟩ := exists_conjTranspose_mul_self hA
  exact permanent_conjTranspose_mul_self_im U

theorem _root_.Matrix.PosSemidef.permanent_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ (A.permanent).re := by
  obtain ⟨U, rfl⟩ := exists_conjTranspose_mul_self hA
  rw [permanent_conjTranspose_mul_self_re_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (Nat.cast_nonneg _)

/-- **Loewner Monotonicity of the Permanent (Lemma 1.2):**
for any Hermitian PSD `A, B`, `per(A).re ≤ per(A + B).re`. -/
theorem _root_.Matrix.PosSemidef.permanent_add_ge {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.permanent).re ≤ ((A + B).permanent).re := by
  obtain ⟨U, rfl⟩ := exists_conjTranspose_mul_self hA
  obtain ⟨V, rfl⟩ := exists_conjTranspose_mul_self hB
  let W : Matrix (n ⊕ n) n ℂ := Matrix.of fun k j =>
    match k with
    | Sum.inl a => U a j
    | Sum.inr b => V b j
  have hW : Wᴴ * W = Uᴴ * U + Vᴴ * V := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, W, Matrix.of_apply]
  rw [← hW, permanent_conjTranspose_mul_self_re_eq, permanent_conjTranspose_mul_self_re_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let emb : (n → n) ↪ (n → n ⊕ n) :=
    ⟨fun g i => Sum.inl (g i), fun g₁ g₂ h => funext fun i => Sum.inl.inj (congr_fun h i)⟩
  calc
    ∑ g : n → n, Complex.normSq (gramSymSum U g)
      = ∑ f ∈ Finset.univ.map emb, Complex.normSq (gramSymSum W f) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun g _ => rfl
    _ ≤ ∑ f : n → n ⊕ n, Complex.normSq (gramSymSum W f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Complex.normSq_nonneg _)

/-! ### Part 2: Self-Conjugate Cauchy–Schwarz Reduction & Correlation Normalization -/

lemma _root_.Matrix.IsHermitian.hadamard_transpose_apply {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (i j : n) : (A ⊙ Aᵀ) i j = ((Complex.normSq (A i j) : ℝ) : ℂ) := by
  have hji : A j i = star (A i j) := by
    have := hA.apply j i
    simpa using this.symm
  simp only [Matrix.hadamard_apply, Matrix.transpose_apply, hji, mul_star_eq_normSq]

lemma _root_.Matrix.IsHermitian.permanent_hadamard_transpose_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A ⊙ Aᵀ).permanent).re = ∑ σ : Equiv.Perm n, ∏ i : n, Complex.normSq (A (σ i) i) := by
  have h : (A ⊙ Aᵀ).permanent =
      ((∑ σ : Equiv.Perm n, ∏ i : n, Complex.normSq (A (σ i) i) : ℝ) : ℂ) := by
    simp only [Matrix.permanent, hA.hadamard_transpose_apply]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- **Self-Conjugate Cauchy–Schwarz Inequality (Lemma 1.1(2)):**
`per(A ⊙ B).re² ≤ per(A ⊙ Aᵀ).re * per(B ⊙ Bᵀ).re` for Hermitian PSD `A, B`. -/
theorem _root_.Matrix.PosSemidef.permanent_hadamard_re_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A ⊙ B).permanent).re ^ 2 ≤ ((A ⊙ Aᵀ).permanent).re * ((B ⊙ Bᵀ).permanent).re := by
  have hAB : (A ⊙ B).PosSemidef := hA.hadamard hB
  have hre : 0 ≤ ((A ⊙ B).permanent).re := hAB.permanent_re_nonneg
  have him : ((A ⊙ B).permanent).im = 0 := hAB.permanent_im_eq_zero
  have hnorm_eq : ((A ⊙ B).permanent).re = ‖(A ⊙ B).permanent‖ := by
    have hEq : (A ⊙ B).permanent = (((A ⊙ B).permanent).re : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    conv_rhs => rw [hEq]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  have htri : ‖(A ⊙ B).permanent‖ ≤
      ∑ σ : Equiv.Perm n, ‖∏ i : n, A (σ i) i‖ * ‖∏ i : n, B (σ i) i‖ := by
    rw [Matrix.permanent]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    simp only [Matrix.hadamard_apply, Finset.prod_mul_distrib, norm_mul, le_refl]
  have hsq : ((A ⊙ B).permanent).re ^ 2 ≤
      (∑ σ : Equiv.Perm n, ‖∏ i : n, A (σ i) i‖ * ‖∏ i : n, B (σ i) i‖) ^ 2 := by
    rw [hnorm_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm n))
    (fun σ => ‖∏ i : n, A (σ i) i‖) (fun σ => ‖∏ i : n, B (σ i) i‖)
  have hAeq : ∑ σ : Equiv.Perm n, ‖∏ i : n, A (σ i) i‖ ^ 2 = ((A ⊙ Aᵀ).permanent).re := by
    rw [hA.isHermitian.permanent_hadamard_transpose_re]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => (normSq_eq_norm_sq _).symm
  have hBeq : ∑ σ : Equiv.Perm n, ‖∏ i : n, B (σ i) i‖ ^ 2 = ((B ⊙ Bᵀ).permanent).re := by
    rw [hB.isHermitian.permanent_hadamard_transpose_re]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => (normSq_eq_norm_sq _).symm
  calc
    ((A ⊙ B).permanent).re ^ 2
      ≤ (∑ σ : Equiv.Perm n, ‖∏ i : n, A (σ i) i‖ * ‖∏ i : n, B (σ i) i‖) ^ 2 := hsq
    _ ≤ (∑ σ : Equiv.Perm n, ‖∏ i : n, A (σ i) i‖ ^ 2) *
          (∑ σ : Equiv.Perm n, ‖∏ i : n, B (σ i) i‖ ^ 2) := hcs
    _ = ((A ⊙ Aᵀ).permanent).re * ((B ⊙ Bᵀ).permanent).re := by rw [hAeq, hBeq]

/-- Reduction of Chollet's conjecture to the self-conjugate case `per(A ⊙ Aᵀ) ≤ per(A)²`. -/
theorem chollet_of_self_conj {n : Type*} [Fintype n] [DecidableEq n]
    (hself : ∀ A : Matrix n n ℂ, A.PosSemidef →
      ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2)
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A ⊙ B).permanent).re ≤ (A.permanent).re * (B.permanent).re := by
  have h1 := hA.permanent_hadamard_re_sq_le hB
  have h2 := hself A hA
  have h3 := hself B hB
  have hA0 := hA.permanent_re_nonneg
  have hB0 := hB.permanent_re_nonneg
  have hAB0 := (hA.hadamard hB).permanent_re_nonneg
  have hAA0 := (hA.hadamard hA.transpose).permanent_re_nonneg
  have hBB0 := (hB.hadamard hB.transpose).permanent_re_nonneg
  have hsq : ((A ⊙ B).permanent).re ^ 2 ≤ ((A.permanent).re * (B.permanent).re) ^ 2 := by
    calc
      ((A ⊙ B).permanent).re ^ 2
        ≤ ((A ⊙ Aᵀ).permanent).re * ((B ⊙ Bᵀ).permanent).re := h1
      _ ≤ ((A.permanent).re) ^ 2 * ((B.permanent).re) ^ 2 :=
            mul_le_mul h2 h3 hBB0 (sq_nonneg _)
      _ = ((A.permanent).re * (B.permanent).re) ^ 2 := by ring
  nlinarith [mul_nonneg hA0 hB0]

/-- A Hermitian PSD correlation matrix: `A.PosSemidef` with unit diagonal `A i i = 1`. -/
def IsCorrMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  A.PosSemidef ∧ ∀ i : n, A i i = 1

lemma IsCorrMatrix.normSq_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsCorrMatrix A) (i j : n) :
    Complex.normSq (A i j) ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp [hA.2 i]
  · let x : n → ℂ := Pi.single i (A i j) - Pi.single j 1
    have hx := hA.1.re_dotProduct_nonneg x
    have hji : A j i = star (A i j) := by
      have := hA.1.isHermitian.apply j i
      simpa using this.symm
    have hAx : ∀ k : n, (A *ᵥ x) k = A k i * A i j - A k j := fun k => by
      simp only [mulVec, dotProduct, x, Pi.sub_apply, Pi.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_one]
    have hcalc : star x ⬝ᵥ (A *ᵥ x) = 1 - ((Complex.normSq (A i j) : ℝ) : ℂ) := by
      simp only [dotProduct, hAx, x, Pi.star_apply, Pi.sub_apply, star_sub, Pi.single_apply,
        apply_ite star, star_zero, star_one, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, hA.2 i, hA.2 j, hji,
        star_mul_eq_normSq]
      ring
    rw [hcalc] at hx
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hx
    linarith

lemma IsCorrMatrix.norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsCorrMatrix A) (i j : n) :
    ‖A i j‖ ≤ 1 := by
  have h := hA.normSq_le_one i j
  rw [normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (A i j)]

lemma permanent_diagonal_mul_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d e : n → ℂ) (M : Matrix n n ℂ) :
    (diagonal d * M * diagonal e).permanent = (∏ i : n, d i * e i) * M.permanent := by
  simp only [Matrix.permanent, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  calc
    ∏ i : n, d (σ i) * M (σ i) i * e i
      = (∏ i : n, d (σ i)) * (∏ i : n, M (σ i) i) * (∏ i : n, e i) := by
          simp only [Finset.prod_mul_distrib]
    _ = (∏ i : n, d i) * (∏ i : n, M (σ i) i) * (∏ i : n, e i) := by
          rw [Fintype.prod_equiv σ _ _ (fun _ => rfl)]
    _ = (∏ i : n, d i * e i) * ∏ i : n, M (σ i) i := by
          rw [Finset.prod_mul_distrib]; ring

/-- Reduction of the self-conjugate Chollet inequality to correlation matrices. -/
theorem chollet_self_conj_of_corr {n : Type*} [Fintype n] [DecidableEq n]
    (hcorr : ∀ C : Matrix n n ℂ, IsCorrMatrix C →
      ((C ⊙ Cᵀ).permanent).re ≤ ((C.permanent).re) ^ 2)
    (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    ((A ⊙ Aᵀ).permanent).re ≤ ((A.permanent).re) ^ 2 := by
  by_cases hzero : ∃ i : n, A i i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hcol : A *ᵥ Pi.single i₀ (1 : ℂ) = 0 := by
      rw [← hA.dotProduct_mulVec_zero_iff]
      simp [dotProduct, mulVec, Pi.single_apply, hi₀]
    have hAi₀ : ∀ k : n, A k i₀ = 0 := fun k => by
      have := congr_fun hcol k
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    have hpA : A.permanent = 0 := by
      rw [Matrix.permanent]
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hAi₀ (σ i₀))
    have hpAA : (A ⊙ Aᵀ).permanent = 0 := by
      rw [Matrix.permanent]
      refine Finset.sum_eq_zero fun σ _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [Matrix.hadamard_apply, hAi₀ (σ i₀)]
    simp [hpA, hpAA]
  · push Not at hzero
    have hdiag_im : ∀ i : n, (A i i).im = 0 := fun i =>
      (Complex.nonneg_iff.mp hA.diag_nonneg).2.symm
    have hdiag_pos : ∀ i : n, 0 < (A i i).re := fun i => by
      have hge : 0 ≤ (A i i).re := (Complex.nonneg_iff.mp hA.diag_nonneg).1
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso
        apply hzero i
        exact Complex.ext heq.symm (hdiag_im i)
    let d : n → ℝ := fun i => Real.sqrt (A i i).re
    have hd_pos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hdiag_pos i)
    have hd_sq : ∀ i, ((d i : ℂ) * (d i : ℂ)) = A i i := fun i => by
      apply Complex.ext
      · simp [d, Real.mul_self_sqrt (le_of_lt (hdiag_pos i))]
      · simp [hdiag_im i]
    let Dinv : Matrix n n ℂ := diagonal (fun i => ((d i)⁻¹ : ℂ))
    have hDinv_herm : Dinvᴴ = Dinv := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Dinv]
      · simp [Dinv, h, Ne.symm h]
    let C : Matrix n n ℂ := Dinvᴴ * A * Dinv
    have hC_corr : IsCorrMatrix C := by
      refine ⟨hA.conjTranspose_mul_mul_same Dinv, fun i => ?_⟩
      simp only [C, hDinv_herm, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_eq]
      rw [← hd_sq i]
      have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos i))
      field_simp [hne]
    have hA_eq : A = diagonal (fun i => (d i : ℂ)) * C * diagonal (fun i => (d i : ℂ)) := by
      ext i j
      simp only [C, hDinv_herm, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_eq]
      have hni : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos i))
      have hnj : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos j))
      field_simp [hni, hnj]
    have hAA_eq : A ⊙ Aᵀ =
        diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * (C ⊙ Cᵀ) *
        diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]
      rw [hA.isHermitian.hadamard_transpose_apply, hC_corr.1.isHermitian.hadamard_transpose_apply]
      have hij : A i j = (d i : ℂ) * C i j * (d j : ℂ) := by
        have := congr_fun (congr_fun hA_eq i) j
        simpa [Matrix.mul_apply, Matrix.diagonal_apply] using this
      simp only [hij, map_mul, Complex.normSq_ofReal]
      push_cast
      ring
    have hperA : (A.permanent).re = (∏ i : n, d i ^ 2) * (C.permanent).re := by
      have h1 : A.permanent = ((∏ i : n, d i ^ 2 : ℝ) : ℂ) * C.permanent := by
        rw [hA_eq, permanent_diagonal_mul_mul_diagonal]
        congr 1
        push_cast
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [h1, Complex.re_ofReal_mul]
    have hperAA : ((A ⊙ Aᵀ).permanent).re = (∏ i : n, d i ^ 2) ^ 2 * ((C ⊙ Cᵀ).permanent).re := by
      have h1 : (A ⊙ Aᵀ).permanent = (((∏ i : n, d i ^ 2) ^ 2 : ℝ) : ℂ) * (C ⊙ Cᵀ).permanent := by
        rw [hAA_eq, permanent_diagonal_mul_mul_diagonal]
        congr 1
        rw [← Finset.prod_pow]
        push_cast
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [h1, Complex.re_ofReal_mul]
    rw [hperAA, hperA, mul_pow]
    exact mul_le_mul_of_nonneg_left (hcorr C hC_corr) (sq_nonneg _)

lemma IsCorrMatrix.submatrix_perm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsCorrMatrix A) (π : Equiv.Perm n) :
    IsCorrMatrix (A.submatrix π π) ∧
      (A.submatrix π π).permanent = A.permanent ∧
      ((A.submatrix π π) ⊙ (A.submatrix π π)ᵀ).permanent = (A ⊙ Aᵀ).permanent := by
  refine ⟨⟨hA.1.submatrix π, fun i => hA.2 (π i)⟩, ?_, ?_⟩
  · have hsub : A.submatrix π π = (A.submatrix π id).submatrix id π := rfl
    rw [hsub, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]
  · have htr : (A.submatrix π π) ⊙ (A.submatrix π π)ᵀ = (A ⊙ Aᵀ).submatrix π π := by
      ext i j; rfl
    rw [htr]
    have hsub : (A ⊙ Aᵀ).submatrix π π = ((A ⊙ Aᵀ).submatrix π id).submatrix id π := rfl
    rw [hsub, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

lemma IsCorrMatrix.diag_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsCorrMatrix A) (u : n → ℂ) (hu : ∀ i, star (u i) * u i = 1) :
    IsCorrMatrix (diagonal (star u) * A * diagonal u) ∧
      (diagonal (star u) * A * diagonal u).permanent = A.permanent ∧
      (diagonal (star u) * A * diagonal u) ⊙ (diagonal (star u) * A * diagonal u)ᵀ = A ⊙ Aᵀ := by
  have hdiagH : (diagonal u)ᴴ = diagonal (star u) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hpsd : (diagonal (star u) * A * diagonal u).PosSemidef := by
    rw [← hdiagH]
    exact hA.1.conjTranspose_mul_mul_same (diagonal u)
  refine ⟨⟨hpsd, fun i => ?_⟩, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, Pi.star_apply,
      hA.2 i, mul_one, hu i]
  · rw [permanent_diagonal_mul_mul_diagonal]
    simp only [Pi.star_apply, hu, Finset.prod_const_one, one_mul]
  · ext i j
    simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, Pi.star_apply]
    calc
      star (u i) * A i j * u j * (star (u j) * A j i * u i)
        = (star (u i) * u i) * (star (u j) * u j) * (A i j * A j i) := by ring
      _ = A i j * A j i := by rw [hu i, hu j]; ring

/-- For any `n ≥ 2` correlation matrix `A`, there exists a correlation matrix `A'` with
identical permanents whose maximum off-diagonal magnitude `r ∈ [0, 1]` sits at `(n-2, n-1)`
as a nonnegative real number `A' (n-2) (n-1) = r`. -/
theorem IsCorrMatrix.exists_max_offdiag_normalized {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsCorrMatrix A) :
    ∃ (A' : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
      IsCorrMatrix A' ∧
      A'.permanent = A.permanent ∧
      (A' ⊙ A'ᵀ).permanent = (A ⊙ Aᵀ).permanent ∧
      r ∈ Set.Icc (0 : ℝ) 1 ∧
      A' ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = (r : ℂ) ∧
      ∀ i j : Fin n, i ≠ j → ‖A' i j‖ ≤ r := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hSne : S.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [S, Fin.ext_iff]
  obtain ⟨⟨i₀, j₀⟩, hmem, hmax⟩ := S.exists_max_image (fun p => ‖A p.1 p.2‖) hSne
  have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hmem).2
  let il1 : Fin n := ⟨n - 2, by omega⟩
  let il2 : Fin n := ⟨n - 1, by omega⟩
  have hil12 : il1 ≠ il2 := by
    simp only [il1, il2, ne_eq, Fin.mk.injEq]; omega
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap il1 i₀
  let k : Fin n := τ₁.symm j₀
  have hkil1 : k ≠ il1 := by
    intro h
    have : j₀ = i₀ := by
      calc j₀ = τ₁ k := (τ₁.apply_symm_apply j₀).symm
        _ = τ₁ il1 := by rw [h]
        _ = i₀ := Equiv.swap_apply_left _ _
    exact hij₀ this.symm
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap il2 k
  let π : Equiv.Perm (Fin n) := τ₂.trans τ₁
  have hπ1 : π il1 = i₀ := by
    simp only [π, Equiv.trans_apply, τ₂, Equiv.swap_apply_of_ne_of_ne hil12 hkil1.symm,
      τ₁, Equiv.swap_apply_left]
  have hπ2 : π il2 = j₀ := by
    simp only [π, Equiv.trans_apply, τ₂, Equiv.swap_apply_left, k, Equiv.apply_symm_apply]
  let A₁ := A.submatrix π π
  obtain ⟨hA₁_corr, hA₁_per, hA₁_perAA⟩ := hA.submatrix_perm π
  let z : ℂ := A₁ il1 il2
  let r : ℝ := ‖z‖
  let θ : ℂ := if z = 0 then 1 else star z / (r : ℂ)
  have hθ_unit : star θ * θ = 1 := by
    by_cases hz : z = 0
    · simp [θ, hz]
    · have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr hz
      have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      have hrc : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      simp only [θ, if_neg hz, star_div₀, star_star, hrc]
      rw [div_mul_div_comm, mul_star_eq_normSq, normSq_eq_norm_sq]
      change ((r ^ 2 : ℝ) : ℂ) / ((r : ℂ) * (r : ℂ)) = 1
      push_cast
      field_simp [hr0c]
  have hzθ : z * θ = (r : ℂ) := by
    by_cases hz : z = 0
    · simp [θ, hz, r]
    · have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr hz
      have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      simp only [θ, if_neg hz]
      rw [mul_div_assoc', mul_star_eq_normSq, normSq_eq_norm_sq]
      change ((r ^ 2 : ℝ) : ℂ) / (r : ℂ) = (r : ℂ)
      push_cast
      field_simp [hr0c]
  let u : Fin n → ℂ := fun i => if i = il2 then θ else 1
  have hu : ∀ i, star (u i) * u i = 1 := fun i => by
    by_cases hi : i = il2
    · simp only [u, if_pos hi, hθ_unit]
    · simp [u, hi]
  let A' := diagonal (star u) * A₁ * diagonal u
  obtain ⟨hA'_corr, hA'_per, hA'_AA⟩ := hA₁_corr.diag_unitary_conj u hu
  refine ⟨A', r, hA'_corr, hA'_per.trans hA₁_per, by rw [hA'_AA, hA₁_perAA],
    ⟨norm_nonneg z, hA₁_corr.norm_le_one il1 il2⟩, ?_, ?_⟩
  · change A' il1 il2 = (r : ℂ)
    simp only [A', Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, Pi.star_apply, u,
      if_neg hil12, star_one, one_mul]
    exact hzθ
  · intro i j hij
    have hnorm_u : ∀ k, ‖u k‖ = 1 := fun k => by
      have hk := hu k
      have hk' := congr_arg Complex.re hk
      rw [star_mul_eq_normSq, Complex.ofReal_re, Complex.one_re, normSq_eq_norm_sq] at hk'
      nlinarith [norm_nonneg (u k)]
    have hEntry : ‖A' i j‖ = ‖A (π i) (π j)‖ := by
      simp only [A', A₁, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
        Matrix.submatrix_apply, Pi.star_apply, norm_mul, norm_star, hnorm_u, one_mul, mul_one]
    rw [hEntry]
    have hmem' : (π i, π j) ∈ S := by
      simp [S, π.injective.ne hij]
    have hle := hmax (π i, π j) hmem'
    simpa [r, z, A₁, hπ1, hπ2] using hle

/-! ### Part 3: Lieb's Permanental Inequality (1966) via Exact Sum-of-Squares Decomposition -/

/-- Rectangular permanent of the submatrix of `M` on row subset `T` and column subset `S`. -/
noncomputable def rectPerm {m n : Type*} [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (S : Finset n) (T : Finset m) : ℂ :=
  ∑ e : ↥S ≃ ↥T, ∏ i : ↥S, M (e i).1 i.1

/-- Canonical Gram amplitude on a `k`-element subset `S` via a fixed equivalence `Fin r ≃ ↥S`. -/
noncomputable def subsetGramAmp {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (r : ℕ) (S : Finset n) (hS : S.card = r) (f : Fin r → m) : ℂ :=
  let eS : Fin r ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  gramSymSum (Matrix.of fun a t => U a (eS t).1) f

/-- Exact Gram compound factorization for rectangular permanents of `Uᴴ * U`. -/
theorem rectPerm_gram_identity {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (r : ℕ) (S T : Finset n) (hS : S.card = r) (hT : T.card = r) :
    (Fintype.card (Equiv.Perm (Fin r)) : ℂ) * rectPerm (Uᴴ * U) S T =
      ∑ f : Fin r → m, star (subsetGramAmp U r T hT f) * subsetGramAmp U r S hS f := by
  let eS : Fin r ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let eT : Fin r ≃ ↥T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
  let US : Matrix m (Fin r) ℂ := Matrix.of fun a t => U a (eS t).1
  let UT : Matrix m (Fin r) ℂ := Matrix.of fun a t => U a (eT t).1
  have hrec : rectPerm (Uᴴ * U) S T =
      ∑ π : Equiv.Perm (Fin r), ∏ t : Fin r, (UTᴴ * US) (π t) t := by
    let eEquiv : Equiv.Perm (Fin r) ≃ (↥S ≃ ↥T) :=
      { toFun := fun π => (eS.symm.trans π).trans eT
        invFun := fun e => (eS.trans e).trans eT.symm
        left_inv := fun π => by ext t; simp
        right_inv := fun e => by ext x; simp }
    rw [rectPerm, ← Fintype.sum_equiv eEquiv _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Fintype.prod_equiv eS _ _ (fun _ => rfl)]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [eEquiv, UT, US, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hrec, card_perm_mul_sum_perm_conjTranspose_mul UT US]
  rfl

def sumGetLeft {α β : Type*} : ∀ x : α ⊕ β, x.isLeft → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => Bool.noConfusion h

def sumGetRight {α β : Type*} : ∀ x : α ⊕ β, x.isRight → β
  | Sum.inr b, _ => b
  | Sum.inl _, h => Bool.noConfusion h

lemma sum_inl_getLeft {α β : Type*} : ∀ (x : α ⊕ β) (hx : x.isLeft), Sum.inl (sumGetLeft x hx) = x
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => Bool.noConfusion h

lemma sum_inr_getRight {α β : Type*} : ∀ (x : α ⊕ β) (hx : x.isRight), Sum.inr (sumGetRight x hx) = x
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => Bool.noConfusion h

lemma sumGetLeft_eq {α β : Type*} {x : α ⊕ β} (hx : x.isLeft) {a : α} (h : x = Sum.inl a) :
    sumGetLeft x hx = a := by subst h; rfl

lemma sumGetRight_eq {α β : Type*} {x : α ⊕ β} (hx : x.isRight) {b : β} (h : x = Sum.inr b) :
    sumGetRight x hx = b := by subst h; rfl

lemma sum_isLeft_of_not_isRight {α β : Type*} : ∀ {x : α ⊕ β}, ¬x.isRight → x.isLeft
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => (h rfl).elim

lemma sum_isRight_of_not_isLeft {α β : Type*} : ∀ {x : α ⊕ β}, ¬x.isLeft → x.isRight
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => (h rfl).elim

private abbrev BlockPermTuple (n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (K : ℕ) :=
  Σ k : Fin (K + 1),
    Σ I₁ : {s : Finset n₁ // s.card = k.1},
    Σ I₂ : {s : Finset n₁ // s.card = k.1},
    Σ J₁ : {s : Finset n₂ // s.card = k.1},
    Σ J₂ : {s : Finset n₂ // s.card = k.1},
      (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))

/-- Bijection decomposing `Perm (n₁ ⊕ n₂)` by the cross-block transfer subsets `(I₁, I₂, J₁, J₂)`. -/
private def permBlockData {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (σ : Equiv.Perm (n₁ ⊕ n₂)) :
    Σ k : ℕ,
      Σ I₁ : {s : Finset n₁ // s.card = k},
      Σ I₂ : {s : Finset n₁ // s.card = k},
      Σ J₁ : {s : Finset n₂ // s.card = k},
      Σ J₂ : {s : Finset n₂ // s.card = k},
        (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ)) := by
  let I₁ : Finset n₁ := Finset.univ.filter fun i => (σ (Sum.inl i)).isRight
  let I₂ : Finset n₁ := Finset.univ.filter fun i => (σ.symm (Sum.inl i)).isRight
  let J₁ : Finset n₂ := Finset.univ.filter fun j => (σ.symm (Sum.inr j)).isLeft
  let J₂ : Finset n₂ := Finset.univ.filter fun j => (σ (Sum.inr j)).isLeft
  let e₁₂ : ↥I₁ ≃ ↥J₁ :=
    { toFun := fun x =>
        ⟨sumGetRight (σ (Sum.inl x.1)) (Finset.mem_filter.mp x.2).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := congr_arg σ.symm (sum_inr_getRight (σ (Sum.inl x.1)) (Finset.mem_filter.mp x.2).2)
            rw [Equiv.symm_apply_apply] at h; simp [h]⟩⟩
      invFun := fun y =>
        ⟨sumGetLeft (σ.symm (Sum.inr y.1)) (Finset.mem_filter.mp y.2).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := congr_arg σ (sum_inl_getLeft (σ.symm (Sum.inr y.1)) (Finset.mem_filter.mp y.2).2)
            rw [Equiv.apply_symm_apply] at h; simp [h]⟩⟩
      left_inv := fun x => Subtype.ext (sumGetLeft_eq _ (by rw [sum_inr_getRight, Equiv.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (sumGetRight_eq _ (by rw [sum_inl_getLeft, Equiv.apply_symm_apply])) }
  let e₂₁ : ↥J₂ ≃ ↥I₂ :=
    { toFun := fun y =>
        ⟨sumGetLeft (σ (Sum.inr y.1)) (Finset.mem_filter.mp y.2).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := congr_arg σ.symm (sum_inl_getLeft (σ (Sum.inr y.1)) (Finset.mem_filter.mp y.2).2)
            rw [Equiv.symm_apply_apply] at h; simp [h]⟩⟩
      invFun := fun x =>
        ⟨sumGetRight (σ.symm (Sum.inl x.1)) (Finset.mem_filter.mp x.2).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := congr_arg σ (sum_inr_getRight (σ.symm (Sum.inl x.1)) (Finset.mem_filter.mp x.2).2)
            rw [Equiv.apply_symm_apply] at h; simp [h]⟩⟩
      left_inv := fun y => Subtype.ext (sumGetRight_eq _ (by rw [sum_inl_getLeft, Equiv.symm_apply_apply]))
      right_inv := fun x => Subtype.ext (sumGetLeft_eq _ (by rw [sum_inr_getRight, Equiv.apply_symm_apply])) }
  let e₁₁ : ↥(I₁ᶜ) ≃ ↥(I₂ᶜ) :=
    { toFun := fun x =>
        ⟨sumGetLeft (σ (Sum.inl x.1)) (sum_isLeft_of_not_isRight (by simpa [I₁] using x.2)),
          by
            have h := congr_arg σ.symm (sum_inl_getLeft (σ (Sum.inl x.1))
              (sum_isLeft_of_not_isRight (by simpa [I₁] using x.2)))
            rw [Equiv.symm_apply_apply] at h; simp [I₂, h]⟩
      invFun := fun y =>
        ⟨sumGetLeft (σ.symm (Sum.inl y.1)) (sum_isLeft_of_not_isRight (by simpa [I₂] using y.2)),
          by
            have h := congr_arg σ (sum_inl_getLeft (σ.symm (Sum.inl y.1))
              (sum_isLeft_of_not_isRight (by simpa [I₂] using y.2)))
            rw [Equiv.apply_symm_apply] at h; simp [I₁, h]⟩
      left_inv := fun x => Subtype.ext (sumGetLeft_eq _ (by rw [sum_inl_getLeft, Equiv.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (sumGetLeft_eq _ (by rw [sum_inl_getLeft, Equiv.apply_symm_apply])) }
  let e₂₂ : ↥(J₂ᶜ) ≃ ↥(J₁ᶜ) :=
    { toFun := fun x =>
        ⟨sumGetRight (σ (Sum.inr x.1)) (sum_isRight_of_not_isLeft (by simpa [J₂] using x.2)),
          by
            have h := congr_arg σ.symm (sum_inr_getRight (σ (Sum.inr x.1))
              (sum_isRight_of_not_isLeft (by simpa [J₂] using x.2)))
            rw [Equiv.symm_apply_apply] at h; simp [J₁, h]⟩
      invFun := fun y =>
        ⟨sumGetRight (σ.symm (Sum.inr y.1)) (sum_isRight_of_not_isLeft (by simpa [J₁] using y.2)),
          by
            have h := congr_arg σ (sum_inr_getRight (σ.symm (Sum.inr y.1))
              (sum_isRight_of_not_isLeft (by simpa [J₁] using y.2)))
            rw [Equiv.apply_symm_apply] at h; simp [J₂, h]⟩
      left_inv := fun x => Subtype.ext (sumGetRight_eq _ (by rw [sum_inr_getRight, Equiv.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (sumGetRight_eq _ (by rw [sum_inr_getRight, Equiv.apply_symm_apply])) }
  have hcard12 : I₁.card = J₁.card := by simpa using Fintype.card_congr e₁₂
  have hcard11 : Fintype.card n₁ - I₁.card = Fintype.card n₁ - I₂.card := by
    simpa using Fintype.card_congr e₁₁
  have hcardI2 : I₂.card = I₁.card := by
    have h1 : I₁.card ≤ Fintype.card n₁ := Finset.card_le_univ I₁
    have h2 : I₂.card ≤ Fintype.card n₁ := Finset.card_le_univ I₂
    omega
  have hcardJ2 : J₂.card = I₁.card := by
    have h21 : J₂.card = I₂.card := by simpa using Fintype.card_congr e₂₁
    omega
  exact ⟨I₁.card, ⟨I₁, rfl⟩, ⟨I₂, hcardI2⟩, ⟨J₁, hcard12.symm⟩, ⟨J₂, hcardJ2⟩,
    (e₁₁, e₁₂, e₂₁, e₂₂)⟩

private def permOfBlockData {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (k : ℕ) (I₁ I₂ : {s : Finset n₁ // s.card = k}) (J₁ J₂ : {s : Finset n₂ // s.card = k})
    (e₁₁ : ↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) (e₁₂ : ↥I₁.1 ≃ ↥J₁.1)
    (e₂₁ : ↥J₂.1 ≃ ↥I₂.1) (e₂₂ : ↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ)) : Equiv.Perm (n₁ ⊕ n₂) where
  toFun
    | Sum.inl i =>
        if hi : i ∈ I₁.1 then Sum.inr (e₁₂ ⟨i, hi⟩).1
        else Sum.inl (e₁₁ ⟨i, Finset.mem_compl.mpr hi⟩).1
    | Sum.inr j =>
        if hj : j ∈ J₂.1 then Sum.inl (e₂₁ ⟨j, hj⟩).1
        else Sum.inr (e₂₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
  invFun
    | Sum.inl i =>
        if hi : i ∈ I₂.1 then Sum.inr (e₂₁.symm ⟨i, hi⟩).1
        else Sum.inl (e₁₁.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
    | Sum.inr j =>
        if hj : j ∈ J₁.1 then Sum.inl (e₁₂.symm ⟨j, hj⟩).1
        else Sum.inr (e₂₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
  left_inv := by
    rintro (i | j)
    · by_cases hi : i ∈ I₁.1
      · simp only [dif_pos hi, dif_pos (e₁₂ ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hnot : (e₁₁ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ I₂.1 :=
          Finset.mem_compl.mp (e₁₁ ⟨i, Finset.mem_compl.mpr hi⟩).2
        simp only [dif_neg hi, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hj : j ∈ J₂.1
      · simp only [dif_pos hj, dif_pos (e₂₁ ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hnot : (e₂₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ J₁.1 :=
          Finset.mem_compl.mp (e₂₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
        simp only [dif_neg hj, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv := by
    rintro (i | j)
    · by_cases hi : i ∈ I₂.1
      · simp only [dif_pos hi, dif_pos (e₂₁.symm ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hnot : (e₁₁.symm ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ I₁.1 :=
          Finset.mem_compl.mp (e₁₁.symm ⟨i, Finset.mem_compl.mpr hi⟩).2
        simp only [dif_neg hi, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply]
    · by_cases hj : j ∈ J₁.1
      · simp only [dif_pos hj, dif_pos (e₁₂.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hnot : (e₂₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ J₂.1 :=
          Finset.mem_compl.mp (e₂₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
        simp only [dif_neg hj, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **Lieb's Permanental Inequality (1966):**
For any Hermitian PSD `A : Matrix n₁ n₁ ℂ`, Hermitian PSD `D : Matrix n₂ n₂ ℂ`,
and arbitrary `B : Matrix n₁ n₂ ℂ`,
`per(fromBlocks A B Bᴴ D).re ≥ per(A).re * per(D).re`. -/
theorem permanent_fromBlocks_ge_mul {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ} (B : Matrix n₁ n₂ ℂ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (A.permanent).re * (D.permanent).re ≤ ((Matrix.fromBlocks A B Bᴴ D).permanent).re := by
  obtain ⟨U, rfl⟩ := exists_conjTranspose_mul_self hA
  obtain ⟨V, rfl⟩ := exists_conjTranspose_mul_self hD
  -- Partition `Perm (n₁ ⊕ n₂)` by `k = |I₁ σ| ∈ Finset.range (min |n₁| |n₂| + 1)`
  let K : ℕ := min (Fintype.card n₁) (Fintype.card n₂)
  let c : ℕ → ℂ := fun k =>
    ∑ I₁ : {s : Finset n₁ // s.card = k},
    ∑ I₂ : {s : Finset n₁ // s.card = k},
    ∑ J₁ : {s : Finset n₂ // s.card = k},
    ∑ J₂ : {s : Finset n₂ // s.card = k},
      rectPerm (Uᴴ * U) I₁.1ᶜ I₂.1ᶜ *
      star (rectPerm B J₁.1 I₁.1) *
      rectPerm B J₂.1 I₂.1 *
      rectPerm (Vᴴ * V) J₂.1ᶜ J₁.1ᶜ
  -- Step 1: exact expansion `per(fromBlocks (Uᴴ*U) B Bᴴ (Vᴴ*V)) = ∑ k ∈ range (K + 1), c k`
  have hdecomp : (Matrix.fromBlocks (Uᴴ * U) B Bᴴ (Vᴴ * V)).permanent =
      ∑ k ∈ Finset.range (K + 1), c k := by
    -- Express the RHS as a single sum over the sigma type of valid block tuples
    let fwd : Equiv.Perm (n₁ ⊕ n₂) → BlockPermTuple n₁ n₂ K := fun σ =>
      let d := permBlockData σ
      have hk : d.1 < K + 1 := by
        have h1 : d.1 ≤ Fintype.card n₁ := d.2.1.2 ▸ Finset.card_le_univ _
        have h2 : d.1 ≤ Fintype.card n₂ := d.2.2.2.1.2 ▸ Finset.card_le_univ _
        omega
      ⟨⟨d.1, hk⟩, d.2⟩
    let bwd : BlockPermTuple n₁ n₂ K → Equiv.Perm (n₁ ⊕ n₂) := fun t =>
      permOfBlockData t.1.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
        t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2
    have hleft_inv : ∀ σ : Equiv.Perm (n₁ ⊕ n₂), bwd (fwd σ) = σ := fun σ => by
      ext x
      cases x with
      | inl i =>
        change (if hi : i ∈ Finset.univ.filter (fun i => (σ (Sum.inl i)).isRight)
          then Sum.inr (sumGetRight (σ (Sum.inl i)) (Finset.mem_filter.mp hi).2)
          else Sum.inl (sumGetLeft (σ (Sum.inl i)) _)) = σ (Sum.inl i)
        by_cases hi : i ∈ Finset.univ.filter fun i => (σ (Sum.inl i)).isRight
        · rw [dif_pos hi]; exact sum_inr_getRight _ _
        · rw [dif_neg hi]; exact sum_inl_getLeft _ _
      | inr j =>
        change (if hj : j ∈ Finset.univ.filter (fun j => (σ (Sum.inr j)).isLeft)
          then Sum.inl (sumGetLeft (σ (Sum.inr j)) (Finset.mem_filter.mp hj).2)
          else Sum.inr (sumGetRight (σ (Sum.inr j)) _)) = σ (Sum.inr j)
        by_cases hj : j ∈ Finset.univ.filter fun j => (σ (Sum.inr j)).isLeft
        · rw [dif_pos hj]; exact sum_inl_getLeft _ _
        · rw [dif_neg hj]; exact sum_inr_getRight _ _
    have hbwd_inj : Function.Injective bwd := by
      rintro ⟨⟨k₁, hk₁⟩, ⟨sI₁, hsI₁⟩, ⟨sI₂, hsI₂⟩, ⟨sJ₁, hsJ₁⟩, ⟨sJ₂, hsJ₂⟩, e₁₁, e₁₂, e₂₁, e₂₂⟩
        ⟨⟨k₂, hk₂⟩, ⟨sI₁', hsI₁'⟩, ⟨sI₂', hsI₂'⟩, ⟨sJ₁', hsJ₁'⟩, ⟨sJ₂', hsJ₂'⟩, e₁₁', e₁₂', e₂₁', e₂₂'⟩ h
      have hI₁ : sI₁ = sI₁' := by
        ext i
        have h1 : (bwd ⟨⟨k₁, hk₁⟩, ⟨sI₁, hsI₁⟩, ⟨sI₂, hsI₂⟩, ⟨sJ₁, hsJ₁⟩, ⟨sJ₂, hsJ₂⟩, e₁₁, e₁₂, e₂₁, e₂₂⟩ (Sum.inl i)).isRight = true ↔ i ∈ sI₁ := by
          by_cases hi : i ∈ sI₁ <;> simp [bwd, permOfBlockData, hi]
        have h2 : (bwd ⟨⟨k₂, hk₂⟩, ⟨sI₁', hsI₁'⟩, ⟨sI₂', hsI₂'⟩, ⟨sJ₁', hsJ₁'⟩, ⟨sJ₂', hsJ₂'⟩, e₁₁', e₁₂', e₂₁', e₂₂'⟩ (Sum.inl i)).isRight = true ↔ i ∈ sI₁' := by
          by_cases hi : i ∈ sI₁' <;> simp [bwd, permOfBlockData, hi]
        rw [← h1, h, h2]
      have hI₂ : sI₂ = sI₂' := by
        ext i
        have h1 : ((bwd ⟨⟨k₁, hk₁⟩, ⟨sI₁, hsI₁⟩, ⟨sI₂, hsI₂⟩, ⟨sJ₁, hsJ₁⟩, ⟨sJ₂, hsJ₂⟩, e₁₁, e₁₂, e₂₁, e₂₂⟩).symm (Sum.inl i)).isRight = true ↔ i ∈ sI₂ := by
          dsimp only [bwd, permOfBlockData, Equiv.symm, Equiv.coe_fn_mk]
          by_cases hi : i ∈ sI₂ <;> simp [hi]
        have h2 : ((bwd ⟨⟨k₂, hk₂⟩, ⟨sI₁', hsI₁'⟩, ⟨sI₂', hsI₂'⟩, ⟨sJ₁', hsJ₁'⟩, ⟨sJ₂', hsJ₂'⟩, e₁₁', e₁₂', e₂₁', e₂₂'⟩).symm (Sum.inl i)).isRight = true ↔ i ∈ sI₂' := by
          dsimp only [bwd, permOfBlockData, Equiv.symm, Equiv.coe_fn_mk]
          by_cases hi : i ∈ sI₂' <;> simp [hi]
        rw [← h1, h, h2]
      have hJ₁ : sJ₁ = sJ₁' := by
        ext j
        have h1 : ((bwd ⟨⟨k₁, hk₁⟩, ⟨sI₁, hsI₁⟩, ⟨sI₂, hsI₂⟩, ⟨sJ₁, hsJ₁⟩, ⟨sJ₂, hsJ₂⟩, e₁₁, e₁₂, e₂₁, e₂₂⟩).symm (Sum.inr j)).isLeft = true ↔ j ∈ sJ₁ := by
          dsimp only [bwd, permOfBlockData, Equiv.symm, Equiv.coe_fn_mk]
          by_cases hj : j ∈ sJ₁ <;> simp [hj]
        have h2 : ((bwd ⟨⟨k₂, hk₂⟩, ⟨sI₁', hsI₁'⟩, ⟨sI₂', hsI₂'⟩, ⟨sJ₁', hsJ₁'⟩, ⟨sJ₂', hsJ₂'⟩, e₁₁', e₁₂', e₂₁', e₂₂'⟩).symm (Sum.inr j)).isLeft = true ↔ j ∈ sJ₁' := by
          dsimp only [bwd, permOfBlockData, Equiv.symm, Equiv.coe_fn_mk]
          by_cases hj : j ∈ sJ₁' <;> simp [hj]
        rw [← h1, h, h2]
      have hJ₂ : sJ₂ = sJ₂' := by
        ext j
        have h1 : (bwd ⟨⟨k₁, hk₁⟩, ⟨sI₁, hsI₁⟩, ⟨sI₂, hsI₂⟩, ⟨sJ₁, hsJ₁⟩, ⟨sJ₂, hsJ₂⟩, e₁₁, e₁₂, e₂₁, e₂₂⟩ (Sum.inr j)).isLeft = true ↔ j ∈ sJ₂ := by
          by_cases hj : j ∈ sJ₂ <;> simp [bwd, permOfBlockData, hj]
        have h2 : (bwd ⟨⟨k₂, hk₂⟩, ⟨sI₁', hsI₁'⟩, ⟨sI₂', hsI₂'⟩, ⟨sJ₁', hsJ₁'⟩, ⟨sJ₂', hsJ₂'⟩, e₁₁', e₁₂', e₂₁', e₂₂'⟩ (Sum.inr j)).isLeft = true ↔ j ∈ sJ₂' := by
          by_cases hj : j ∈ sJ₂' <;> simp [bwd, permOfBlockData, hj]
        rw [← h1, h, h2]
      have hk : k₁ = k₂ := by
        dsimp only at hsI₁ hsI₁'
        rw [← hsI₁, hI₁, hsI₁']
      subst hk; subst hI₁; subst hI₂; subst hJ₁; subst hJ₂
      have he₁₁ : e₁₁ = e₁₁' := by
        ext ⟨i, hi⟩
        have hni : i ∉ sI₁ := Finset.mem_compl.mp hi
        have hx := congr_arg (fun ρ : Equiv.Perm (n₁ ⊕ n₂) => ρ (Sum.inl i)) h
        change (if h' : i ∈ sI₁ then _ else Sum.inl (e₁₁ ⟨i, _⟩).1) =
               (if h' : i ∈ sI₁ then _ else Sum.inl (e₁₁' ⟨i, _⟩).1) at hx
        simp only [dif_neg hni, Sum.inl.injEq] at hx
        exact hx
      have he₁₂ : e₁₂ = e₁₂' := by
        ext ⟨i, hi⟩
        have hx := congr_arg (fun ρ : Equiv.Perm (n₁ ⊕ n₂) => ρ (Sum.inl i)) h
        change (if h' : i ∈ sI₁ then Sum.inr (e₁₂ ⟨i, h'⟩).1 else _) =
               (if h' : i ∈ sI₁ then Sum.inr (e₁₂' ⟨i, h'⟩).1 else _) at hx
        simp only [dif_pos hi, Sum.inr.injEq] at hx
        exact hx
      have he₂₁ : e₂₁ = e₂₁' := by
        ext ⟨j, hj⟩
        have hx := congr_arg (fun ρ : Equiv.Perm (n₁ ⊕ n₂) => ρ (Sum.inr j)) h
        change (if h' : j ∈ sJ₂ then Sum.inl (e₂₁ ⟨j, h'⟩).1 else _) =
               (if h' : j ∈ sJ₂ then Sum.inl (e₂₁' ⟨j, h'⟩).1 else _) at hx
        simp only [dif_pos hj, Sum.inl.injEq] at hx
        exact hx
      have he₂₂ : e₂₂ = e₂₂' := by
        ext ⟨j, hj⟩
        have hnj : j ∉ sJ₂ := Finset.mem_compl.mp hj
        have hx := congr_arg (fun ρ : Equiv.Perm (n₁ ⊕ n₂) => ρ (Sum.inr j)) h
        change (if h' : j ∈ sJ₂ then _ else Sum.inr (e₂₂ ⟨j, _⟩).1) =
               (if h' : j ∈ sJ₂ then _ else Sum.inr (e₂₂' ⟨j, _⟩).1) at hx
        simp only [dif_neg hnj, Sum.inr.injEq] at hx
        exact hx
      subst he₁₁; subst he₁₂; subst he₂₁; subst he₂₂; rfl
    let instProd (k : Fin (K + 1)) (I₁ I₂ : {s : Finset n₁ // s.card = k.1})
        (J₁ J₂ : {s : Finset n₂ // s.card = k.1}) :
        Fintype ((↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))) :=
      instFintypeProd _ _
    let instJ₂ (k : Fin (K + 1)) (I₁ I₂ : {s : Finset n₁ // s.card = k.1})
        (J₁ : {s : Finset n₂ // s.card = k.1}) :
        Fintype (Σ J₂ : {s : Finset n₂ // s.card = k.1},
          (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))) :=
      @Sigma.instFintype _ _ (fun J₂ => instProd k I₁ I₂ J₁ J₂) inferInstance
    let instJ₁ (k : Fin (K + 1)) (I₁ I₂ : {s : Finset n₁ // s.card = k.1}) :
        Fintype (Σ J₁ : {s : Finset n₂ // s.card = k.1},
          Σ J₂ : {s : Finset n₂ // s.card = k.1},
            (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))) :=
      @Sigma.instFintype _ _ (fun J₁ => instJ₂ k I₁ I₂ J₁) inferInstance
    let instI₂ (k : Fin (K + 1)) (I₁ : {s : Finset n₁ // s.card = k.1}) :
        Fintype (Σ I₂ : {s : Finset n₁ // s.card = k.1},
          Σ J₁ : {s : Finset n₂ // s.card = k.1},
          Σ J₂ : {s : Finset n₂ // s.card = k.1},
            (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))) :=
      @Sigma.instFintype _ _ (fun I₂ => instJ₁ k I₁ I₂) inferInstance
    let instI₁ (k : Fin (K + 1)) :
        Fintype (Σ I₁ : {s : Finset n₁ // s.card = k.1},
          Σ I₂ : {s : Finset n₁ // s.card = k.1},
          Σ J₁ : {s : Finset n₂ // s.card = k.1},
          Σ J₂ : {s : Finset n₂ // s.card = k.1},
            (↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ)) × (↥I₁.1 ≃ ↥J₁.1) × (↥J₂.1 ≃ ↥I₂.1) × (↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ))) :=
      @Sigma.instFintype _ _ (fun I₁ => instI₂ k I₁) inferInstance
    let : Fintype (BlockPermTuple n₁ n₂ K) :=
      @Sigma.instFintype _ _ (fun k => instI₁ k) inferInstance
    let hbij : Equiv.Perm (n₁ ⊕ n₂) ≃ BlockPermTuple n₁ n₂ K :=
      { toFun := fwd
        invFun := bwd
        left_inv := hleft_inv
        right_inv := fun t => hbwd_inj (hleft_inv (bwd t)) }
    rw [Matrix.permanent, Fintype.sum_equiv hbij _ (fun t => ∏ x : n₁ ⊕ n₂,
      (Matrix.fromBlocks (Uᴴ * U) B Bᴴ (Vᴴ * V)) (bwd t x) x) (fun σ => by
        have hinv : bwd (hbij σ) = σ := hleft_inv σ
        rw [hinv])]
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range c (K + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I₁ _ =>
      Finset.sum_congr rfl fun I₂ _ =>
      Finset.sum_congr rfl fun J₁ _ =>
      Finset.sum_congr rfl fun J₂ _ => ?_
    -- Factor product for fixed (I₁, I₂, J₁, J₂) and sum over (e₁₁, e₁₂, e₂₁, e₂₂)
    have hprod : ∀ e₁₁ : ↥(I₁.1ᶜ) ≃ ↥(I₂.1ᶜ), ∀ e₁₂ : ↥I₁.1 ≃ ↥J₁.1,
        ∀ e₂₁ : ↥J₂.1 ≃ ↥I₂.1, ∀ e₂₂ : ↥(J₂.1ᶜ) ≃ ↥(J₁.1ᶜ),
        (∏ x : n₁ ⊕ n₂, (Matrix.fromBlocks (Uᴴ * U) B Bᴴ (Vᴴ * V))
          (permOfBlockData k.1 I₁ I₂ J₁ J₂ e₁₁ e₁₂ e₂₁ e₂₂ x) x) =
        (∏ i : ↥(I₁.1ᶜ), (Uᴴ * U) (e₁₁ i).1 i.1) *
        (∏ i : ↥I₁.1, star (B i.1 (e₁₂ i).1)) *
        (∏ j : ↥J₂.1, B (e₂₁ j).1 j.1) *
        (∏ j : ↥(J₂.1ᶜ), (Vᴴ * V) (e₂₂ j).1 j.1) := by
      intro e₁₁ e₁₂ e₂₁ e₂₂
      rw [Fintype.prod_sum_type]
      have hL : (∏ i : n₁, (Matrix.fromBlocks (Uᴴ * U) B Bᴴ (Vᴴ * V))
          (permOfBlockData k.1 I₁ I₂ J₁ J₂ e₁₁ e₁₂ e₂₁ e₂₂ (Sum.inl i)) (Sum.inl i)) =
          (∏ i : ↥(I₁.1ᶜ), (Uᴴ * U) (e₁₁ i).1 i.1) * (∏ i : ↥I₁.1, star (B i.1 (e₁₂ i).1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : n₁ => i ∈ I₁.1)]
        rw [mul_comm]
        congr 1
        · rw [show Finset.univ.filter (fun i : n₁ => ¬i ∈ I₁.1) = I₁.1ᶜ by ext i; simp,
            ← Finset.prod_coe_sort (I₁.1ᶜ)]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hni : i.1 ∉ I₁.1 := Finset.mem_compl.mp i.2
          simp [permOfBlockData, hni]
        · rw [show Finset.univ.filter (fun i : n₁ => i ∈ I₁.1) = I₁.1 by ext i; simp,
            ← Finset.prod_coe_sort I₁.1]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [permOfBlockData, i.2, Matrix.conjTranspose_apply]
      have hR : (∏ j : n₂, (Matrix.fromBlocks (Uᴴ * U) B Bᴴ (Vᴴ * V))
          (permOfBlockData k.1 I₁ I₂ J₁ J₂ e₁₁ e₁₂ e₂₁ e₂₂ (Sum.inr j)) (Sum.inr j)) =
          (∏ j : ↥J₂.1, B (e₂₁ j).1 j.1) * (∏ j : ↥(J₂.1ᶜ), (Vᴴ * V) (e₂₂ j).1 j.1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : n₂ => j ∈ J₂.1)]
        congr 1
        · rw [show Finset.univ.filter (fun j : n₂ => j ∈ J₂.1) = J₂.1 by ext j; simp,
            ← Finset.prod_coe_sort J₂.1]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [permOfBlockData, j.2]
        · rw [show Finset.univ.filter (fun j : n₂ => ¬j ∈ J₂.1) = J₂.1ᶜ by ext j; simp,
            ← Finset.prod_coe_sort (J₂.1ᶜ)]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hnj : j.1 ∉ J₂.1 := Finset.mem_compl.mp j.2
          simp [permOfBlockData, hnj]
      rw [hL, hR]; ring
    simp only [bwd, hprod]
    have hBconj : ∑ e₁₂ : ↥I₁.1 ≃ ↥J₁.1, ∏ i : ↥I₁.1, star (B i.1 (e₁₂ i).1) =
        star (rectPerm B J₁.1 I₁.1) := by
      rw [rectPerm, star_sum]
      refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) (Equiv.refl _) |>.trans
        { toFun := Equiv.symm, invFun := Equiv.symm,
          left_inv := Equiv.symm_symm, right_inv := Equiv.symm_symm }) _ _ fun e₁₂ => ?_
      rw [star_prod]
      refine Fintype.prod_equiv e₁₂ _ _ fun i => ?_
      simp
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hBconj]
    rfl
  -- Step 2: `c 0 = (Uᴴ * U).permanent * (Vᴴ * V).permanent`
  have hc0 : c 0 = (Uᴴ * U).permanent * (Vᴴ * V).permanent := by
    have hSub0₁ : ∀ s : {s : Finset n₁ // s.card = 0}, s = ⟨∅, Finset.card_empty⟩ := fun s =>
      Subtype.ext (Finset.card_eq_zero.mp s.2)
    have hSub0₂ : ∀ s : {s : Finset n₂ // s.card = 0}, s = ⟨∅, Finset.card_empty⟩ := fun s =>
      Subtype.ext (Finset.card_eq_zero.mp s.2)
    have : Unique {s : Finset n₁ // s.card = 0} :=
      ⟨⟨⟨∅, Finset.card_empty⟩⟩, hSub0₁⟩
    have : Unique {s : Finset n₂ // s.card = 0} :=
      ⟨⟨⟨∅, Finset.card_empty⟩⟩, hSub0₂⟩
    simp only [c, Fintype.sum_unique]
    have hdef₁ : (default : {s : Finset n₁ // s.card = 0}).1 = ∅ :=
      Finset.card_eq_zero.mp (default : {s : Finset n₁ // s.card = 0}).2
    have hdef₂ : (default : {s : Finset n₂ // s.card = 0}).1 = ∅ :=
      Finset.card_eq_zero.mp (default : {s : Finset n₂ // s.card = 0}).2
    have hB0 : rectPerm B ∅ ∅ = 1 := by
      rw [rectPerm]
      have : Unique (↥(∅ : Finset n₂) ≃ ↥(∅ : Finset n₁)) :=
        ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun e => by ext ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim⟩
      simp
    have hA0 : rectPerm (Uᴴ * U) (∅ : Finset n₁)ᶜ (∅ : Finset n₁)ᶜ = (Uᴴ * U).permanent := by
      rw [rectPerm, Matrix.permanent]
      let eU : ↥((∅ : Finset n₁)ᶜ) ≃ n₁ :=
        { toFun := Subtype.val, invFun := fun i => ⟨i, by simp⟩,
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
      refine Fintype.sum_equiv (Equiv.equivCongr eU eU) _ _ fun e => ?_
      refine Fintype.prod_equiv eU _ _ fun x => ?_
      simp [eU]
    have hD0 : rectPerm (Vᴴ * V) (∅ : Finset n₂)ᶜ (∅ : Finset n₂)ᶜ = (Vᴴ * V).permanent := by
      rw [rectPerm, Matrix.permanent]
      let eU : ↥((∅ : Finset n₂)ᶜ) ≃ n₂ :=
        { toFun := Subtype.val, invFun := fun j => ⟨j, by simp⟩,
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
      refine Fintype.sum_equiv (Equiv.equivCongr eU eU) _ _ fun e => ?_
      refine Fintype.prod_equiv eU _ _ fun x => ?_
      simp [eU]
    rw [hdef₁, hdef₂, hB0, hA0, hD0, star_one, mul_one, mul_one]
  -- Step 3: for every `k ≤ K`, `(c k).re ≥ 0` via exact sum-of-squares factorization!
  have hc_nonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ (c k).re := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let r : ℕ := Fintype.card n₁ - k
    let s : ℕ := Fintype.card n₂ - k
    have hr_card : ∀ I : {s : Finset n₁ // s.card = k}, I.1ᶜ.card = r := fun I => by
      have := Finset.card_compl_add_card I.1; rw [I.2] at this; omega
    have hs_card : ∀ J : {s : Finset n₂ // s.card = k}, J.1ᶜ.card = s := fun J => by
      have := Finset.card_compl_add_card J.1; rw [J.2] at this; omega
    let ca : ℂ := (Fintype.card (Equiv.Perm (Fin r)) : ℂ)
    let cd : ℂ := (Fintype.card (Equiv.Perm (Fin s)) : ℂ)
    have hca_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin r)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcd_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin s)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfac : ca * cd * c k =
        ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
          ((Complex.normSq (∑ I : {s : Finset n₁ // s.card = k},
            ∑ J : {s : Finset n₂ // s.card = k},
              star (subsetGramAmp U r I.1ᶜ (hr_card I) f) *
              subsetGramAmp V s J.1ᶜ (hs_card J) g *
              rectPerm B J.1 I.1) : ℝ) : ℂ) := by
      simp only [c, Finset.mul_sum]
      calc
        ∑ I₁ : {s : Finset n₁ // s.card = k},
        ∑ I₂ : {s : Finset n₁ // s.card = k},
        ∑ J₁ : {s : Finset n₂ // s.card = k},
        ∑ J₂ : {s : Finset n₂ // s.card = k},
          ca * cd * (rectPerm (Uᴴ * U) I₁.1ᶜ I₂.1ᶜ * star (rectPerm B J₁.1 I₁.1) *
            rectPerm B J₂.1 I₂.1 * rectPerm (Vᴴ * V) J₂.1ᶜ J₁.1ᶜ)
          = ∑ I₁ : {s : Finset n₁ // s.card = k},
            ∑ I₂ : {s : Finset n₁ // s.card = k},
            ∑ J₁ : {s : Finset n₂ // s.card = k},
            ∑ J₂ : {s : Finset n₂ // s.card = k},
            ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
              (star (subsetGramAmp U r I₂.1ᶜ (hr_card I₂) f) *
               subsetGramAmp V s J₂.1ᶜ (hs_card J₂) g *
               rectPerm B J₂.1 I₂.1) *
              star (star (subsetGramAmp U r I₁.1ᶜ (hr_card I₁) f) *
               subsetGramAmp V s J₁.1ᶜ (hs_card J₁) g *
               rectPerm B J₁.1 I₁.1) := by
            refine Finset.sum_congr rfl fun I₁ _ =>
              Finset.sum_congr rfl fun I₂ _ =>
              Finset.sum_congr rfl fun J₁ _ =>
              Finset.sum_congr rfl fun J₂ _ => ?_
            have hA' := rectPerm_gram_identity U r I₁.1ᶜ I₂.1ᶜ (hr_card I₁) (hr_card I₂)
            have hD' := rectPerm_gram_identity V s J₂.1ᶜ J₁.1ᶜ (hs_card J₂) (hs_card J₁)
            have hrew :
                ca * cd * (rectPerm (Uᴴ * U) I₁.1ᶜ I₂.1ᶜ * star (rectPerm B J₁.1 I₁.1) *
                  rectPerm B J₂.1 I₂.1 * rectPerm (Vᴴ * V) J₂.1ᶜ J₁.1ᶜ) =
                (ca * rectPerm (Uᴴ * U) I₁.1ᶜ I₂.1ᶜ) *
                (cd * rectPerm (Vᴴ * V) J₂.1ᶜ J₁.1ᶜ) *
                (star (rectPerm B J₁.1 I₁.1) * rectPerm B J₂.1 I₂.1) := by ring
            rw [hrew, hA', hD']
            simp only [Finset.sum_mul, Finset.mul_sum, star_mul, star_star]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
            ring
        _ = ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
              (∑ I₂ : {s : Finset n₁ // s.card = k}, ∑ J₂ : {s : Finset n₂ // s.card = k},
                star (subsetGramAmp U r I₂.1ᶜ (hr_card I₂) f) *
                subsetGramAmp V s J₂.1ᶜ (hs_card J₂) g *
                rectPerm B J₂.1 I₂.1) *
              star (∑ I₁ : {s : Finset n₁ // s.card = k}, ∑ J₁ : {s : Finset n₂ // s.card = k},
                star (subsetGramAmp U r I₁.1ᶜ (hr_card I₁) f) *
                subsetGramAmp V s J₁.1ᶜ (hs_card J₁) g *
                rectPerm B J₁.1 I₁.1) := by
            simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
            -- Swap sums cleanly via product-type equivalences
            let P := {s : Finset n₁ // s.card = k} × {s : Finset n₂ // s.card = k}
            have hlhs :
                ∑ I₁ : {s : Finset n₁ // s.card = k}, ∑ I₂ : {s : Finset n₁ // s.card = k},
                ∑ J₁ : {s : Finset n₂ // s.card = k}, ∑ J₂ : {s : Finset n₂ // s.card = k},
                ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
                  (star (subsetGramAmp U r I₂.1ᶜ (hr_card I₂) f) *
                    subsetGramAmp V s J₂.1ᶜ (hs_card J₂) g * rectPerm B J₂.1 I₂.1) *
                  star (star (subsetGramAmp U r I₁.1ᶜ (hr_card I₁) f) *
                    subsetGramAmp V s J₁.1ᶜ (hs_card J₁) g * rectPerm B J₁.1 I₁.1) =
                ∑ p₁ : P, ∑ p₂ : P, ∑ fg : (Fin r → n₁) × (Fin s → n₂),
                  (star (subsetGramAmp U r p₂.1.1ᶜ (hr_card p₂.1) fg.1) *
                    subsetGramAmp V s p₂.2.1ᶜ (hs_card p₂.2) fg.2 * rectPerm B p₂.2.1 p₂.1.1) *
                  star (star (subsetGramAmp U r p₁.1.1ᶜ (hr_card p₁.1) fg.1) *
                    subsetGramAmp V s p₁.2.1ᶜ (hs_card p₁.2) fg.2 * rectPerm B p₁.2.1 p₁.1.1) := by
              simp only [P, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun I₁ _ => ?_
              rw [Finset.sum_comm]
            have hrhs' :
                ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
                ∑ I₁ : {s : Finset n₁ // s.card = k}, ∑ J₁ : {s : Finset n₂ // s.card = k},
                ∑ I₂ : {s : Finset n₁ // s.card = k}, ∑ J₂ : {s : Finset n₂ // s.card = k},
                  (star (subsetGramAmp U r I₂.1ᶜ (hr_card I₂) f) *
                    subsetGramAmp V s J₂.1ᶜ (hs_card J₂) g * rectPerm B J₂.1 I₂.1) *
                  star (star (subsetGramAmp U r I₁.1ᶜ (hr_card I₁) f) *
                    subsetGramAmp V s J₁.1ᶜ (hs_card J₁) g * rectPerm B J₁.1 I₁.1) =
                ∑ fg : (Fin r → n₁) × (Fin s → n₂), ∑ p₁ : P, ∑ p₂ : P,
                  (star (subsetGramAmp U r p₂.1.1ᶜ (hr_card p₂.1) fg.1) *
                    subsetGramAmp V s p₂.2.1ᶜ (hs_card p₂.2) fg.2 * rectPerm B p₂.2.1 p₂.1.1) *
                  star (star (subsetGramAmp U r p₁.1.1ᶜ (hr_card p₁.1) fg.1) *
                    subsetGramAmp V s p₁.2.1ᶜ (hs_card p₁.2) fg.2 * rectPerm B p₁.2.1 p₁.1.1) := by
              simp only [P, Fintype.sum_prod_type]
            rw [hlhs, hrhs']
            conv_lhs =>
              arg 2; ext p₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
              ((Complex.normSq (∑ I : {s : Finset n₁ // s.card = k},
                ∑ J : {s : Finset n₂ // s.card = k},
                  star (subsetGramAmp U r I.1ᶜ (hr_card I) f) *
                  subsetGramAmp V s J.1ᶜ (hs_card J) g *
                  rectPerm B J.1 I.1) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
              mul_star_eq_normSq _
    have hre := congr_arg Complex.re hfac
    have hca_cd : (ca * cd * c k).re =
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (Fintype.card (Equiv.Perm (Fin s)) : ℝ)) *
          (c k).re := by
      have : ca * cd = (((Fintype.card (Equiv.Perm (Fin r)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin s)) : ℝ) : ℝ) : ℂ) := by
        simp [ca, cd]
      rw [this, Complex.re_ofReal_mul]
    rw [hca_cd] at hre
    have hrhs_nn : 0 ≤ (∑ f : Fin r → n₁, ∑ g : Fin s → n₂,
        ((Complex.normSq (∑ I : {s : Finset n₁ // s.card = k},
          ∑ J : {s : Finset n₂ // s.card = k},
            star (subsetGramAmp U r I.1ᶜ (hr_card I) f) *
            subsetGramAmp V s J.1ᶜ (hs_card J) g *
            rectPerm B J.1 I.1) : ℝ) : ℂ)).re := by
      simp only [Complex.re_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rw [← hre] at hrhs_nn
    exact nonneg_of_mul_nonneg_right hrhs_nn (mul_pos hca_pos hcd_pos)
  -- Step 4: Conclude `per(fromBlocks).re = (c 0).re + ∑_{k ≥ 1} (c k).re ≥ per(A).re * per(D).re`
  rw [hdecomp, Complex.re_sum, Finset.sum_range_succ']
  have hc0_re : (c 0).re = ((Uᴴ * U).permanent).re * ((Vᴴ * V).permanent).re := by
    rw [hc0, Complex.mul_re, permanent_conjTranspose_mul_self_im U,
      permanent_conjTranspose_mul_self_im V, mul_zero, sub_zero]
  rw [hc0_re]
  have hrest : 0 ≤ ∑ k ∈ Finset.range K, (c (k + 1)).re :=
    Finset.sum_nonneg fun k hk => hc_nonneg (k + 1) (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk; omega))
  linarith

/-- Multi-block Lieb permanental inequality: for any partition `part : α → Fin m`
of a finite index set `α` and any Hermitian PSD `A : Matrix α α ℂ`,
`∏ r : Fin m, per(A[part⁻¹(r)]).re ≤ per(A).re`. -/
theorem lieb_partition {m : ℕ} :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ),
      A.PosSemidef → (part : α → Fin m) →
      ∏ r : Fin m, ((A.submatrix (Subtype.val : {a : α // part a = r} → α) Subtype.val).permanent).re
        ≤ (A.permanent).re := by
  induction m with
  | zero =>
    intro α _ _ A _ part
    have : IsEmpty α := ⟨fun a => Fin.elim0 (part a)⟩
    simp [Matrix.permanent_isEmpty]
  | succ m ih =>
    intro α _ _ A hA part
    let e : {a : α // part a = 0} ⊕ {a : α // part a ≠ 0} ≃ α :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun a =>
          if h : part a = 0 then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
        left_inv := by
          rintro (⟨a, ha⟩ | ⟨a, ha⟩)
          · simp [ha]
          · simp [ha]
        right_inv := fun a => by by_cases h : part a = 0 <;> simp [h] }
    let f0 : {a : α // part a = 0} → α := Subtype.val
    let f1 : {a : α // part a ≠ 0} → α := Subtype.val
    let A0 : Matrix {a : α // part a = 0} {a : α // part a = 0} ℂ := A.submatrix f0 f0
    let A1 : Matrix {a : α // part a ≠ 0} {a : α // part a ≠ 0} ℂ := A.submatrix f1 f1
    let B01 : Matrix {a : α // part a = 0} {a : α // part a ≠ 0} ℂ :=
      Matrix.of fun i j => A i.1 j.1
    have hSub : A.submatrix e e = Matrix.fromBlocks A0 B01 B01ᴴ A1 := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, B01, Matrix.of_apply]
        exact (hA.isHermitian.apply i.1 j.1).symm
      · rfl
    have hper_eq : (A.submatrix e e).permanent = A.permanent := by
      rw [Matrix.permanent, Matrix.permanent]
      refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
      refine Fintype.prod_equiv e _ _ fun x => ?_
      simp
    have hstep : (A0.permanent).re * (A1.permanent).re ≤ (A.permanent).re := by
      rw [← hper_eq, hSub]
      exact permanent_fromBlocks_ge_mul B01 (hA.submatrix _) (hA.submatrix _)
    let part' : {a : α // part a ≠ 0} → Fin m := fun ⟨a, ha⟩ =>
      (part a).pred ha
    have hih := ih A1 (hA.submatrix _) part'
    rw [Fin.prod_univ_succ]
    have hprod_eq :
        ∏ r : Fin m, ((A.submatrix (Subtype.val : {a : α // part a = r.succ} → α) Subtype.val).permanent).re =
        ∏ r : Fin m, ((A1.submatrix (Subtype.val : {b : {a : α // part a ≠ 0} // part' b = r} →
          {a : α // part a ≠ 0}) Subtype.val).permanent).re := by
      refine Finset.prod_congr rfl fun r _ => ?_
      let er : {a : α // part a = r.succ} ≃ {b : {a : α // part a ≠ 0} // part' b = r} :=
        { toFun := fun ⟨a, ha⟩ => ⟨⟨a, by rw [ha]; exact Fin.succ_ne_zero r⟩, by
            simp [part', ha]⟩
          invFun := fun ⟨⟨a, ha⟩, hr⟩ => ⟨a, by
            have := congr_arg Fin.succ hr
            simpa [part', Fin.succ_pred] using this⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      congr 1
      rw [Matrix.permanent, Matrix.permanent]
      refine Fintype.sum_equiv (Equiv.permCongr er) _ _ fun σ => ?_
      refine Fintype.prod_equiv er _ _ fun x => ?_
      simp [A1, er, f1]
    rw [hprod_eq]
    exact le_trans (mul_le_mul_of_nonneg_left hih (hA.submatrix _).permanent_re_nonneg) hstep

/-! ### Part 4: Okumura's Traceless Cubic SOS Lemma and Spectral Bounds (`n = 10`) -/

/-- 1-line Cauchy–Schwarz bound for any zero-sum unit vector in `ℝ^n` (`n ≥ 2`). -/
theorem cauchy_schwarz_traceless {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hsum : ∑ i : Fin n, x i = 0) (hsq : ∑ i : Fin n, x i ^ 2 = 1) (i : Fin n) :
    |x i| ≤ Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) := by
  have hxi : x i = -(∑ j ∈ Finset.univ.erase i, x j) := by
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    linarith
  have hsq_rest : ∑ j ∈ Finset.univ.erase i, x j ^ 2 = 1 - x i ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => x j ^ 2) (Finset.mem_univ i)
    linarith
  have hcs : (∑ j ∈ Finset.univ.erase i, x j) ^ 2 ≤
      ((Finset.univ.erase i).card : ℝ) * ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ => (1 : ℝ)) x
    simpa [one_mul, Finset.sum_const, nsmul_eq_mul] using h
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcard, hsq_rest] at hcs
  have hxi_sq : x i ^ 2 = (∑ j ∈ Finset.univ.erase i, x j) ^ 2 := by rw [hxi, neg_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : x i ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- **Okumura's Sharp Traceless Cubic Bound for `n = 10` (2-line SOS proof):**
if `∑ x_i = 0` and `∑ x_i² = 1`, then `∑ x_i³ ≤ 8 / √90`. -/
theorem okumura_cubic_n10 (x : Fin 10 → ℝ)
    (hsum : ∑ i : Fin 10, x i = 0) (hsq : ∑ i : Fin 10, x i ^ 2 = 1) :
    ∑ i : Fin 10, x i ^ 3 ≤ 8 / Real.sqrt 90 := by
  let a : ℝ := 1 / Real.sqrt 90
  let b : ℝ := 9 * a
  have hs90_pos : (0 : ℝ) < Real.sqrt 90 := Real.sqrt_pos.mpr (by norm_num)
  have hs90_sq : Real.sqrt 90 ^ 2 = 90 := Real.sq_sqrt (by norm_num)
  have hb_eq : b = Real.sqrt (((10 : ℝ) - 1) / (10 : ℝ)) := by
    have hb_nn : 0 ≤ b := by positivity
    rw [← Real.sqrt_sq hb_nn]
    congr 1
    simp only [b, a]
    field_simp [ne_of_gt hs90_pos]
    rw [hs90_sq]; norm_num
  have hsos : 0 ≤ ∑ i : Fin 10, (b - x i) * (x i + a) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hxi : x i ≤ b := by
      rw [hb_eq]
      exact le_trans (le_abs_self _) (cauchy_schwarz_traceless (by omega) x hsum hsq i)
    exact mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg _)
  have hexpand :
      ∑ i : Fin 10, (b - x i) * (x i + a) ^ 2 =
        10 * b * a ^ 2 + (2 * a * b - a ^ 2) * (∑ i : Fin 10, x i) +
        (b - 2 * a) * (∑ i : Fin 10, x i ^ 2) - ∑ i : Fin 10, x i ^ 3 := by
    have hterm : ∀ i : Fin 10, (b - x i) * (x i + a) ^ 2 =
        b * a ^ 2 + (2 * a * b - a ^ 2) * x i + (b - 2 * a) * x i ^ 2 - x i ^ 3 := fun i => by ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand, hsum, hsq, mul_zero, add_zero, mul_one] at hsos
  have hval : 10 * b * a ^ 2 + (b - 2 * a) = 8 / Real.sqrt 90 := by
    simp only [b, a]
    field_simp [ne_of_gt hs90_pos]
    nlinarith [hs90_sq]
  linarith

/-- A real symmetric matrix is Hermitian. -/
lemma _root_.Matrix.IsSymm.isHermitian {n : Type*} {X : Matrix n n ℝ} (hX : X.IsSymm) :
    X.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.eq

/-- Trace of powers of a real symmetric matrix equals the sum of powers of its eigenvalues. -/
lemma _root_.Matrix.IsSymm.trace_pow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) (L : ℕ) :
    (X ^ L).trace = ∑ i : n, (hX.isHermitian.eigenvalues i) ^ L := by
  have hH : X.IsHermitian := hX.isHermitian
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hpow : ∀ k : ℕ, X ^ k = U * diagonal (fun i => (hH.eigenvalues i) ^ k) * star U := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, diagonal_one, Matrix.mul_one, U]
      exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
    | succ k ih =>
      rw [pow_succ, ih]
      have hspec : X = U * diagonal hH.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
      conv_lhs => rhs; rw [hspec]
      calc
        U * diagonal (fun i => hH.eigenvalues i ^ k) * star U * (U * diagonal hH.eigenvalues * star U)
          = U * diagonal (fun i => hH.eigenvalues i ^ k) * (star U * U) *
              diagonal hH.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => hH.eigenvalues i ^ k) * diagonal hH.eigenvalues) * star U := by
              rw [hUU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => hH.eigenvalues i ^ (k + 1)) * star U := by
              rw [diagonal_mul_diagonal]
              simp only [pow_succ]
  rw [hpow L, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Spectral upper bound `tr(X^L) ≤ rho_10 L * N^L` (`2 ≤ L ≤ 10`) for any `10 × 10`
real symmetric traceless matrix `X` with Frobenius norm `N = √(∑ X_{ij}²)`. -/
theorem trace_pow_le_rho_n10 (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX : X.IsSymm) (htr : X.trace = 0) :
    let N : ℝ := Real.sqrt (∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2)
    ∀ L : ℕ, 2 ≤ L → L ≤ 10 →
      (X ^ L).trace ≤ SmallEntry10.rho_10 L * N ^ L := by
  intro N L hL_lo hL_hi
  let e : Fin 10 → ℝ := hX.isHermitian.eigenvalues
  have hsum1 : ∑ i : Fin 10, e i = 0 := by
    have := hX.trace_pow_eq_sum_eigenvalues 1
    simpa [e, htr] using this.symm
  have hX2_tr : (X ^ 2).trace = ∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : X j i = X i j := by
      have := congr_fun (congr_fun hX.eq i) j
      simpa using this
    rw [hji]
  have hsum2 : ∑ i : Fin 10, e i ^ 2 = N ^ 2 := by
    have h2 := hX.trace_pow_eq_sum_eigenvalues 2
    rw [hX2_tr] at h2
    have hnn : 0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, X i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h2]
    exact (Real.sq_sqrt hnn).symm
  rw [hX.trace_pow_eq_sum_eigenvalues L]
  by_cases hN0 : N = 0
  · have hzero : ∀ i : Fin 10, hX.isHermitian.eigenvalues i = 0 := fun i => by
      have hsum0 : ∑ j : Fin 10, e j ^ 2 = 0 := by rw [hsum2, hN0]; norm_num
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (e j))).mp hsum0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have hL0 : L ≠ 0 := by omega
    simp [hzero, zero_pow hL0, hN0]
  · have hN_pos : 0 < N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN0)
    let x : Fin 10 → ℝ := fun i => e i / N
    have hx1 : ∑ i : Fin 10, x i = 0 := by
      simp only [x, ← Finset.sum_div, hsum1, zero_div]
    have hx2 : ∑ i : Fin 10, x i ^ 2 = 1 := by
      simp only [x, div_pow, ← Finset.sum_div, hsum2]
      exact div_self (pow_ne_zero 2 hN0)
    have hscale : ∑ i : Fin 10, e i ^ L = (∑ i : Fin 10, x i ^ L) * N ^ L := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x, div_pow]
      exact (div_mul_cancel₀ _ (pow_ne_zero L hN0)).symm
    rw [hscale]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hN_pos) L)
    -- Bound `∑ x^L ≤ rho_10 L`
    have hcs_b : ∀ i : Fin 10, |x i| ≤ Real.sqrt (9 / 10 : ℝ) := fun i => by
      have := cauchy_schwarz_traceless (by omega) x hx1 hx2 i
      rw [show (((10 : ℕ) : ℝ) - 1) / ((10 : ℕ) : ℝ) = (9 / 10 : ℝ) by norm_num] at this
      exact this
    have hgen : ∑ i : Fin 10, x i ^ L ≤ (Real.sqrt (9 / 10 : ℝ)) ^ (L - 2) := by
      calc
        ∑ i : Fin 10, x i ^ L
          ≤ ∑ i : Fin 10, |x i| ^ (L - 2) * x i ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hsplit : x i ^ L = x i ^ (L - 2) * x i ^ 2 := by
                rw [← pow_add, Nat.sub_add_cancel hL_lo]
              rw [hsplit]
              exact mul_le_mul_of_nonneg_right
                (le_trans (le_abs_self _) (by rw [abs_pow])) (sq_nonneg _)
        _ ≤ ∑ i : Fin 10, (Real.sqrt (9 / 10 : ℝ)) ^ (L - 2) * x i ^ 2 := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg _) (hcs_b i) (L - 2)) (sq_nonneg _)
        _ = (Real.sqrt (9 / 10 : ℝ)) ^ (L - 2) := by
              rw [← Finset.mul_sum, hx2, mul_one]
    have hs910_sq : Real.sqrt (9 / 10 : ℝ) ^ 2 = 9 / 10 := Real.sq_sqrt (by norm_num)
    have hs910_le : Real.sqrt (9 / 10 : ℝ) ≤ 19 / 20 := by
      have hodd := SmallEntry10.odd_sq_gt
      have hnn : (0 : ℝ) ≤ 19 / 20 := by norm_num
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (le_of_lt hodd)
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
    · simp only [SmallEntry10.rho_10, hx2, le_refl]
    · have h3 := okumura_cubic_n10 x hx1 hx2
      have hrho3 : 8 / Real.sqrt 90 ≤ SmallEntry10.rho_10 3 := by
        have hgt := SmallEntry10.rho3_sq_gt
        have hs90_pos : (0 : ℝ) < Real.sqrt 90 := Real.sqrt_pos.mpr (by norm_num)
        have hsq_le : (8 / Real.sqrt 90) ^ 2 ≤ (SmallEntry10.rho_10 3) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          linarith
        have hnn : 0 ≤ SmallEntry10.rho_10 3 := by norm_num [SmallEntry10.rho_10]
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (le_of_lt hs90_pos)]
      exact le_trans h3 hrho3
    · refine le_trans hgen ?_
      simp only [SmallEntry10.rho_10, show (4 : ℕ) - 2 = 2 by rfl, hs910_sq]
      norm_num
    · refine le_trans hgen ?_
      have h5 : SmallEntry10.rho_10 5 = 171 / 200 := by norm_num [SmallEntry10.rho_10]
      rw [h5, show (5 : ℕ) - 2 = 3 by rfl,
        show (Real.sqrt (9 / 10 : ℝ)) ^ 3 = Real.sqrt (9 / 10 : ℝ) ^ 2 * Real.sqrt (9 / 10 : ℝ) by ring,
        hs910_sq]
      linarith [hs910_le]
    · refine le_trans hgen ?_
      simp only [SmallEntry10.rho_10, show (6 : ℕ) - 2 = 4 by rfl]
      rw [show (Real.sqrt (9 / 10 : ℝ)) ^ 4 = (Real.sqrt (9 / 10 : ℝ) ^ 2) ^ 2 by ring, hs910_sq]
      norm_num
    · refine le_trans hgen ?_
      have h7 : SmallEntry10.rho_10 7 = 1539 / 2000 := by norm_num [SmallEntry10.rho_10]
      rw [h7, show (7 : ℕ) - 2 = 5 by rfl,
        show (Real.sqrt (9 / 10 : ℝ)) ^ 5 = (Real.sqrt (9 / 10 : ℝ) ^ 2) ^ 2 * Real.sqrt (9 / 10 : ℝ) by ring,
        hs910_sq]
      linarith [hs910_le]
    · refine le_trans hgen ?_
      simp only [SmallEntry10.rho_10, show (8 : ℕ) - 2 = 6 by rfl]
      rw [show (Real.sqrt (9 / 10 : ℝ)) ^ 6 = (Real.sqrt (9 / 10 : ℝ) ^ 2) ^ 3 by ring, hs910_sq]
      norm_num
    · refine le_trans hgen ?_
      have h9 : SmallEntry10.rho_10 9 = 13851 / 20000 := by norm_num [SmallEntry10.rho_10]
      rw [h9, show (9 : ℕ) - 2 = 7 by rfl,
        show (Real.sqrt (9 / 10 : ℝ)) ^ 7 = (Real.sqrt (9 / 10 : ℝ) ^ 2) ^ 3 * Real.sqrt (9 / 10 : ℝ) by ring,
        hs910_sq]
      linarith [hs910_le]
    · refine le_trans hgen ?_
      simp only [SmallEntry10.rho_10, show (10 : ℕ) - 2 = 8 by rfl]
      rw [show (Real.sqrt (9 / 10 : ℝ)) ^ 8 = (Real.sqrt (9 / 10 : ℝ) ^ 2) ^ 4 by ring, hs910_sq]
      norm_num

/-! ### Part 5: General Sylvester's Criterion, Tridiagonal Minor Formula & Real-to-Complex Bridge -/

/-- **General Sylvester's Criterion over `ℝ`:**
If a real symmetric `n × n` matrix `M` has strictly positive leading principal minors
of every order `1 ≤ k ≤ n`, then `M` is positive definite. -/
theorem sylvester_posDef_of_leading_minors_pos :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm →
      (∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) →
      M.PosDef
  | 0, M, hM, _ =>
    PosDef.of_dotProduct_mulVec_pos hM.isHermitian fun x hx =>
      (hx (funext fun i => Fin.elim0 i)).elim
  | n + 1, M, hM, hmin => by
    let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
        invFun := fun i =>
          if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
        left_inv := by
          rintro (i | ⟨⟩)
          · simp [i.2]
          · simp
        right_inv := fun i => by
          by_cases h : i.1 < n
          · simp [h]
          · have hi : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
            simp [hi] }
    let A : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    let b : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => M i.castSucc (Fin.last n)
    let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => M (Fin.last n) (Fin.last n)
    have hA_symm : A.IsSymm := hM.submatrix Fin.castSucc
    have hA_min : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        0 < (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := fun k hk hk1 => by
      have hsub : A.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          M.submatrix (Fin.castLE (Nat.le_succ_of_le hk)) (Fin.castLE (Nat.le_succ_of_le hk)) := by
        ext i j; rfl
      rw [hsub]
      exact hmin k (Nat.le_succ_of_le hk) hk1
    have hA_pd : A.PosDef := sylvester_posDef_of_leading_minors_pos n A hA_symm hA_min
    have hMe : M.submatrix e e = Matrix.fromBlocks A b bᴴ D := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rfl
      · rfl
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, star_trivial, b, Matrix.of_apply]
        have := congr_fun (congr_fun hM.eq (Fin.last n)) j.castSucc
        simpa using this.symm
      · rfl
    let : Invertible A := hA_pd.isUnit.invertible
    have hdetM : 0 < M.det := by
      have h1 := hmin (n + 1) le_rfl (by omega)
      have heq : M.submatrix (Fin.castLE (le_refl (n + 1))) (Fin.castLE (le_refl (n + 1))) = M := by
        ext i j; rfl
      rwa [heq] at h1
    have hdet_e : (Matrix.fromBlocks A b bᴴ D).det = M.det := by
      rw [← hMe, Matrix.det_submatrix_equiv_self]
    have hdet_schur : M.det = A.det * (D - bᴴ * A⁻¹ * b).det := by
      rw [← hdet_e, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hdetA_pos : 0 < A.det := hA_pd.det_pos
    have hschur_det_pos : 0 < (D - bᴴ * A⁻¹ * b).det := by
      nlinarith
    have hschur_psd : (D - bᴴ * A⁻¹ * b).PosSemidef := by
      let s : ℝ := (D - bᴴ * A⁻¹ * b) () ()
      have hs : 0 < s := by simpa [s, Matrix.det_unique] using hschur_det_pos
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · ext ⟨⟩ ⟨⟩; simp
      · simp only [dotProduct, mulVec, Fintype.sum_unique, star_trivial]
        have : x () * (s * x ()) = s * (x ()) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (le_of_lt hs) (sq_nonneg _)
    have hblocks_psd : (Matrix.fromBlocks A b bᴴ D).PosSemidef :=
      (PosDef.fromBlocks₁₁ b D hA_pd).mpr hschur_psd
    have hM_psd : M.PosSemidef := by
      rw [← posSemidef_submatrix_equiv e, hMe]
      exact hblocks_psd
    exact hM_psd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdetM)

/-- Real symmetric tridiagonal matrix with diagonal `d i` and sub/super-diagonal `e i`. -/
def tridiagMatrix (n : ℕ) (d e : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then d i.1
    else if i.1 + 1 = j.1 then e i.1
    else if j.1 + 1 = i.1 then e j.1
    else 0

lemma tridiagMatrix_isSymm (n : ℕ) (d e : ℕ → ℝ) : (tridiagMatrix n d e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagMatrix, Matrix.of_apply]
  by_cases h1 : i.1 = j.1
  · simp [h1]
  · by_cases h2 : j.1 + 1 = i.1
    · have h3 : ¬(i.1 + 1 = j.1) := by omega
      simp [h1, Ne.symm h1, h2, h3]
    · by_cases h3 : i.1 + 1 = j.1
      · simp [h1, Ne.symm h1, h2, h3]
      · simp [h1, Ne.symm h1, h2, h3]

lemma tridiagMatrix_submatrix_castLE {k n : ℕ} (hk : k ≤ n) (d e : ℕ → ℝ) :
    (tridiagMatrix n d e).submatrix (Fin.castLE hk) (Fin.castLE hk) = tridiagMatrix k d e := by
  ext i j
  simp [tridiagMatrix]

/-- Three-term real leading principal minor recurrence matching `BernsteinReal.tridiagMinor`. -/
def tridiagMinorReal (d e2 : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => d 0
  | j + 2 => d (j + 1) * tridiagMinorReal d e2 (j + 1) - e2 j * tridiagMinorReal d e2 j

lemma tridiagMinor_eval (d e2 : ℕ → Polynomial ℝ) (r : ℝ) :
    ∀ j : ℕ, (CholletOrder10.tridiagMinor d e2 j).eval r =
      tridiagMinorReal (fun i => (d i).eval r) (fun i => (e2 i).eval r) j
  | 0 => by simp [CholletOrder10.tridiagMinor, tridiagMinorReal]
  | 1 => by simp [CholletOrder10.tridiagMinor, tridiagMinorReal]
  | j + 2 => by
    simp only [CholletOrder10.tridiagMinor, tridiagMinorReal, Polynomial.eval_sub,
      Polynomial.eval_mul, tridiagMinor_eval d e2 r (j + 1), tridiagMinor_eval d e2 r j]

/-- Exact determinant of `tridiagMatrix n d e` equals `tridiagMinorReal d (fun i => e i ^ 2) n`. -/
theorem det_tridiagMatrix (d e : ℕ → ℝ) :
    ∀ n : ℕ, (tridiagMatrix n d e).det = tridiagMinorReal d (fun i => e i ^ 2) n
  | 0 => by simp [tridiagMinorReal]
  | 1 => by simp [tridiagMatrix, tridiagMinorReal, Matrix.det_unique]
  | n + 2 => by
    rw [Matrix.det_succ_row (tridiagMatrix (n + 2) d e) (Fin.last (n + 1))]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    -- All entries in row `n+1` with column `j < n` are zero!
    have hzero :
        ∑ j : Fin n, (-1 : ℝ) ^ ((Fin.last (n + 1) : Fin (n + 2)).1 +
          (j.castSucc.castSucc : Fin (n + 2)).1) *
          tridiagMatrix (n + 2) d e (Fin.last (n + 1)) j.castSucc.castSucc *
          ((tridiagMatrix (n + 2) d e).submatrix (Fin.last (n + 1)).succAbove
            j.castSucc.castSucc.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : tridiagMatrix (n + 2) d e (Fin.last (n + 1)) j.castSucc.castSucc = 0 := by
        simp only [tridiagMatrix, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        have h1 : ¬(n + 1 = j.1) := by omega
        have h2 : ¬(n + 1 + 1 = j.1) := by omega
        have h3 : ¬(j.1 = n) := by omega
        simp [h1, h2, h3]
      simp [hj]
    rw [hzero, zero_add]
    -- Diagonal term `j = Fin.last (n + 1)`
    have hsub1 : (tridiagMatrix (n + 2) d e).submatrix (Fin.last (n + 1)).succAbove
        (Fin.last (n + 1)).succAbove = tridiagMatrix (n + 1) d e := by
      ext i j
      simp [tridiagMatrix, Fin.succAbove_last]
    have hdiag_val : tridiagMatrix (n + 2) d e (Fin.last (n + 1)) (Fin.last (n + 1)) = d (n + 1) := by
      simp [tridiagMatrix]
    have hsign1 : (-1 : ℝ) ^ ((Fin.last (n + 1) : Fin (n + 2)).1 +
        (Fin.last (n + 1) : Fin (n + 2)).1) = 1 := by
      simp [← two_mul, pow_mul]
    -- Off-diagonal term `j = (Fin.last n).castSucc`
    have hoff_val : tridiagMatrix (n + 2) d e (Fin.last (n + 1)) (Fin.last n).castSucc = e n := by
      simp only [tridiagMatrix, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      have h2 : ¬(n + 1 + 1 = n) := by omega
      simp [h2]
    have hsign2 : (-1 : ℝ) ^ ((Fin.last (n + 1) : Fin (n + 2)).1 +
        ((Fin.last n).castSucc : Fin (n + 2)).1) = -1 := by
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    -- Submatrix for off-diagonal term: expand along its last column `Fin.last n`
    let M' := (tridiagMatrix (n + 2) d e).submatrix (Fin.last (n + 1)).succAbove
      ((Fin.last n).castSucc).succAbove
    have hdetM' : M'.det = e n * (tridiagMatrix n d e).det := by
      rw [Matrix.det_succ_column M' (Fin.last n), Fin.sum_univ_castSucc]
      have hzero' : ∑ i : Fin n, (-1 : ℝ) ^ ((i.castSucc : Fin (n + 1)).1 +
          (Fin.last n : Fin (n + 1)).1) *
          M' i.castSucc (Fin.last n) *
          (M'.submatrix i.castSucc.succAbove (Fin.last n).succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : M' i.castSucc (Fin.last n) = 0 := by
          simp only [M', Matrix.submatrix_apply, Fin.succAbove_last, tridiagMatrix, Matrix.of_apply]
          have hcol : ((Fin.last n).castSucc : Fin (n + 2)).succAbove (Fin.last n) = Fin.last (n + 1) := by
            ext; simp [Fin.succAbove]
          rw [hcol]
          simp only [Fin.val_castSucc, Fin.val_last]
          have h1 : ¬(i.1 = n + 1) := by omega
          have h2 : ¬(i.1 = n) := by omega
          have h3 : ¬(n + 1 + 1 = i.1) := by omega
          simp [h1, h2, h3]
        simp [hi]
      rw [hzero', zero_add]
      have hlast_val : M' (Fin.last n) (Fin.last n) = e n := by
        simp only [M', Matrix.submatrix_apply, Fin.succAbove_last, tridiagMatrix, Matrix.of_apply]
        have hcol : ((Fin.last n).castSucc : Fin (n + 2)).succAbove (Fin.last n) = Fin.last (n + 1) := by
          ext; simp [Fin.succAbove]
        rw [hcol]
        simp only [Fin.val_castSucc, Fin.val_last]
        simp
      have hsign' : (-1 : ℝ) ^ ((Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1) = 1 := by
        simp [← two_mul, pow_mul]
      have hsub' : M'.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = tridiagMatrix n d e := by
        ext i j
        simp only [M', Matrix.submatrix_apply, Fin.succAbove_last, tridiagMatrix, Matrix.of_apply]
        have hcol : ((Fin.last n).castSucc : Fin (n + 2)).succAbove j.castSucc = j.castSucc.castSucc := by
          ext; simp [Fin.succAbove, Fin.lt_def, j.2]
        rw [hcol]
        simp
      rw [hlast_val, hsign', hsub', one_mul]
    rw [hsub1, hdiag_val, hsign1, hoff_val, hsign2, hdetM',
      det_tridiagMatrix d e (n + 1), det_tridiagMatrix d e n, tridiagMinorReal]
    ring

/-- Sylvester's criterion specialized to symmetric tridiagonal matrices. -/
theorem tridiag_posDef_of_minors_pos (n : ℕ) (d e : ℕ → ℝ)
    (hmin : ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < tridiagMinorReal d (fun i => e i ^ 2) j) :
    (tridiagMatrix n d e).PosDef := by
  refine sylvester_posDef_of_leading_minors_pos n _ (tridiagMatrix_isSymm n d e) ?_
  intro k hk hk1
  rw [tridiagMatrix_submatrix_castLE hk, det_tridiagMatrix]
  exact hmin k hk1 hk

/-- A real symmetric PSD matrix induces a nonnegative Hermitian quadratic form on `ℂ^n`. -/
theorem _root_.Matrix.PosSemidef.real_to_complex_quadForm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) (z : n → ℂ) :
    0 ≤ (star z ⬝ᵥ ((H.map Complex.ofReal) *ᵥ z)).re := by
  let x : n → ℝ := fun i => (z i).re
  let y : n → ℝ := fun i => (z i).im
  have hx := hH.dotProduct_mulVec_nonneg x
  have hy := hH.dotProduct_mulVec_nonneg y
  have hsplit : (star z ⬝ᵥ ((H.map Complex.ofReal) *ᵥ z)).re =
      (x ⬝ᵥ (H *ᵥ x)) + (y ⬝ᵥ (H *ᵥ y)) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hre : ∀ i j : n,
        ((starRingEnd ℂ) (z i) * ((H i j : ℂ) * z j)).re =
          x i * (H i j * x j) + y i * (H i j * y j) := fun i j => by
      simp [x, y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hre i j
  rw [hsplit]
  exact add_nonneg hx hy

end CholletOrder10.AnalyticBase
