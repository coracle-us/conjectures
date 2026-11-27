import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Lieb's Permanental Dominance Conjecture (Order 5): Core Definitions & Engines

This file defines the generalized matrix function `d_chi_H`, establishes its basic algebraic
and Hermitian properties (reality for arbitrary complex representations of finite groups,
invariance under simultaneous conjugation and transposition), builds the Gram-factorization /
Walled-Brauer SOS positivity engine for all six canonical contraction blocks (`B32_2`, `B32_1`,
`B41_1` for `n = 5` and `B22_2`, `B22_1`, `B31_1` for `n = 4`), proves Schur's 1918 dominance
theorem for unitary matrix representations, and proves the universal completeness theorem
`irrep_character_mem_of_orthonormal_reps` reducing arbitrary irreducible representations
`Representation ℂ G V` to explicit orthonormal character tables.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Classical
open Matrix Equiv Finset

namespace LiebOrder5

/-! ## 1. Core Definitions -/

/-- The permutation product `∏ i, A i (σ i)` of a square complex matrix `A`. -/
def permProd {n : Type*} [Fintype n] (A : Matrix n n ℂ) (σ : Equiv.Perm n) : ℂ :=
  ∏ i : n, A i (σ i)

/-- The normalized generalized matrix function (immanant) for a subgroup `H ≤ S_n`
and class function `χ : H → ℂ`:
`d_chi_H H χ A = (χ 1)⁻¹ * ∑ σ : H, χ σ * ∏ i, A i (σ i)`. -/
noncomputable def d_chi_H {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ) (A : Matrix n n ℂ) : ℂ :=
  (χ 1)⁻¹ * ∑ σ : H, χ σ * permProd A σ.1

/-- Conjugate subgroup `π H π⁻¹` inside `Equiv.Perm n`. -/
def conjSubgroup {n : Type*} (π : Equiv.Perm n) (H : Subgroup (Equiv.Perm n)) :
    Subgroup (Equiv.Perm n) :=
  H.map (MulAut.conj π).toMonoidHom

/-- The canonical group isomorphism `H ≃* conjSubgroup π H` given by `σ ↦ π * σ * π⁻¹`. -/
def conjSubgroupEquiv {n : Type*} (π : Equiv.Perm n) (H : Subgroup (Equiv.Perm n)) :
    H ≃* conjSubgroup π H where
  toFun σ := ⟨π * σ.1 * π⁻¹, ⟨σ.1, σ.2, rfl⟩⟩
  invFun τ := ⟨π⁻¹ * τ.1 * π, by
    rcases τ.2 with ⟨σ, hσ, hτ⟩
    have : π⁻¹ * τ.1 * π = σ := by
      rw [← hτ]
      simp [MulAut.conj_apply, mul_assoc]
    simpa [this] using hσ⟩
  left_inv σ := by
    ext
    simp [mul_assoc]
  right_inv τ := by
    ext
    simp [mul_assoc]
  map_mul' σ₁ σ₂ := by
    ext
    simp [mul_assoc]

/-! ## 2. Basic Identities for `permProd`, `Matrix.permanent`, and `d_chi_H` -/

lemma permanent_eq_sum_permProd {n : Type*} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℂ) :
    A.permanent = ∑ σ : Equiv.Perm n, permProd A σ := by
  rw [← Matrix.permanent_transpose]
  rfl

lemma permProd_transpose {n : Type*} [Fintype n] (A : Matrix n n ℂ) (σ : Equiv.Perm n) :
    permProd Aᵀ σ = permProd A σ⁻¹ := by
  unfold permProd
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [Matrix.transpose_apply]

lemma permProd_submatrix {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (π σ : Equiv.Perm n) :
    permProd (A.submatrix π π) σ = permProd A (π * σ * π⁻¹) := by
  unfold permProd
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp [Matrix.submatrix_apply, Equiv.Perm.mul_apply]

lemma permanent_submatrix_perm {n : Type*} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℂ) (π : Equiv.Perm n) :
    (A.submatrix π π).permanent = A.permanent := by
  have h1 : (A.submatrix π π) = (A.submatrix π id).submatrix id π := by
    ext i j; rfl
  rw [h1, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

lemma star_permProd_of_hermitian {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (σ : Equiv.Perm n) :
    star (permProd A σ) = permProd A σ⁻¹ := by
  unfold permProd
  rw [star_prod]
  have h1 : (∏ i : n, star (A i (σ i))) = ∏ i : n, A (σ i) i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hA.apply (σ i) i
  rw [h1]
  exact permProd_transpose A σ

lemma permanent_im_eq_zero {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.permanent.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star A.permanent = A.permanent
  rw [permanent_eq_sum_permProd, star_sum]
  simp_rw [star_permProd_of_hermitian hA]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm n)) _ _ fun _ => rfl

/-- Every finite-dimensional complex representation of a finite group satisfies
`star (ρ.character g) = ρ.character g⁻¹` (proved via Weyl-averaged invariant Gram matrix). -/
theorem char_star_eq_inv {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    star (ρ.character g) = ρ.character g⁻¹ := by
  let b := Module.finBasis ℂ V
  let M : G → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun h => LinearMap.toMatrix b b (ρ h)
  have hM_mul : ∀ h₁ h₂ : G, M (h₁ * h₂) = M h₁ * M h₂ := by
    intro h₁ h₂
    simp [M, map_mul, LinearMap.toMatrix_mul]
  have hM_one : M 1 = 1 := by
    simp [M]
  let Gram : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    ∑ h : G, (M h)ᴴ * M h
  have hGram_psd : Gram.PosSemidef := by
    refine Finset.sum_induction (fun h => (M h)ᴴ * M h) (fun X => X.PosSemidef)
      (fun _ _ hX hY => hX.add hY) Matrix.PosSemidef.zero (fun h _ => ?_)
    exact Matrix.posSemidef_conjTranspose_mul_self (M h)
  have hGram_pd : Gram.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hGram_psd.isHermitian fun v hv => ?_
    have hsum : star v ⬝ᵥ Gram *ᵥ v = ∑ h : G, star v ⬝ᵥ ((M h)ᴴ * M h) *ᵥ v := by
      simp [Gram, Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum]
    have hnonneg : ∀ h : G, 0 ≤ star v ⬝ᵥ ((M h)ᴴ * M h) *ᵥ v := fun h =>
      (Matrix.posSemidef_conjTranspose_mul_self (M h)).dotProduct_mulVec_nonneg v
    have h1_pos : 0 < star v ⬝ᵥ ((M 1)ᴴ * M 1) *ᵥ v := by
      simp only [hM_one, conjTranspose_one, one_mul, one_mulVec]
      exact Matrix.dotProduct_star_self_pos_iff.mpr hv
    calc
      0 < star v ⬝ᵥ ((M 1)ᴴ * M 1) *ᵥ v := h1_pos
      _ ≤ ∑ h : G, star v ⬝ᵥ ((M h)ᴴ * M h) *ᵥ v :=
        Finset.single_le_sum (fun h _ => hnonneg h) (Finset.mem_univ 1)
  have hGram_det : IsUnit Gram.det := isUnit_iff_ne_zero.mpr hGram_pd.det_pos.ne'
  have hGram_inv : Gram * Gram⁻¹ = 1 := Matrix.mul_nonsing_inv Gram hGram_det
  have hGram_inv' : Gram⁻¹ * Gram = 1 := Matrix.nonsing_inv_mul Gram hGram_det
  have hGram_inv_act : (M g)ᴴ * Gram * M g = Gram := by
    simp only [Gram, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change (M g)ᴴ * ((M h)ᴴ * M h) * M g = (M (h * g))ᴴ * M (h * g)
    rw [hM_mul, conjTranspose_mul]
    simp [Matrix.mul_assoc]
  have hM_inv_left : (M g⁻¹)ᴴ * (M g)ᴴ = 1 := by
    rw [← conjTranspose_mul, ← hM_mul, mul_inv_cancel, hM_one, conjTranspose_one]
  have hsim : M g = Gram⁻¹ * (M g⁻¹)ᴴ * Gram := by
    have hstep : Gram * M g = (M g⁻¹)ᴴ * Gram := by
      calc
        Gram * M g = ((M g⁻¹)ᴴ * (M g)ᴴ) * (Gram * M g) := by rw [hM_inv_left, one_mul]
        _ = (M g⁻¹)ᴴ * ((M g)ᴴ * Gram * M g) := by simp [Matrix.mul_assoc]
        _ = (M g⁻¹)ᴴ * Gram := by rw [hGram_inv_act]
    calc
      M g = (Gram⁻¹ * Gram) * M g := by rw [hGram_inv', one_mul]
      _ = Gram⁻¹ * (Gram * M g) := by rw [Matrix.mul_assoc]
      _ = Gram⁻¹ * ((M g⁻¹)ᴴ * Gram) := by rw [hstep]
      _ = Gram⁻¹ * (M g⁻¹)ᴴ * Gram := by rw [Matrix.mul_assoc]
  have htr : (M g).trace = star ((M g⁻¹).trace) := by
    calc
      (M g).trace = (Gram⁻¹ * (M g⁻¹)ᴴ * Gram).trace := by rw [hsim]
      _ = (Gram * (Gram⁻¹ * (M g⁻¹)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Gram * Gram⁻¹) * (M g⁻¹)ᴴ).trace := by rw [Matrix.mul_assoc]
      _ = ((M g⁻¹)ᴴ).trace := by rw [hGram_inv, one_mul]
      _ = star ((M g⁻¹).trace) := Matrix.trace_conjTranspose (M g⁻¹)
  have hchar : ∀ h : G, ρ.character h = (M h).trace := fun h => by
    simp [Representation.character, M, LinearMap.trace_eq_matrix_trace ℂ b]
  rw [hchar g, hchar g⁻¹, htr, star_star]

lemma d_chi_H_im_eq_zero_of_star {n : Type*} [DecidableEq n] [Fintype n]
    {H : Subgroup (Equiv.Perm n)} {χ : H → ℂ}
    (h1 : (χ 1).im = 0) (hstar : ∀ σ : H, star (χ σ) = χ σ⁻¹)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (d_chi_H H χ A).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star (d_chi_H H χ A) = d_chi_H H χ A
  unfold d_chi_H
  have h1s : star (χ 1) = χ 1 := Complex.conj_eq_iff_im.mpr h1
  calc
    star ((χ 1)⁻¹ * ∑ σ : H, χ σ * permProd A σ.1)
        = (χ 1)⁻¹ * star (∑ σ : H, χ σ * permProd A σ.1) := by
          rw [star_mul', star_inv₀, h1s]
    _ = (χ 1)⁻¹ * ∑ σ : H, χ σ * permProd A σ.1 := by
          congr 1
          rw [star_sum]
          calc
            ∑ σ : H, star (χ σ * permProd A σ.1)
                = ∑ σ : H, χ σ⁻¹ * permProd A (σ⁻¹).1 := by
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  rw [star_mul', hstar σ, star_permProd_of_hermitian hA]
                  rfl
            _ = ∑ σ : H, χ σ * permProd A σ.1 :=
                  Fintype.sum_equiv (Equiv.inv H) _ _ fun _ => rfl

lemma d_chi_H_im_eq_zero {n : Type*} [DecidableEq n] [Fintype n]
    {H : Subgroup (Equiv.Perm n)} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (d_chi_H H ρ.character A).im = 0 := by
  refine d_chi_H_im_eq_zero_of_star ?_ (fun σ => char_star_eq_inv ρ σ) hA
  rw [Representation.char_one]
  simp

lemma d_chi_H_conj {n : Type*} [DecidableEq n] [Fintype n]
    (π : Equiv.Perm n) (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ) (A : Matrix n n ℂ) :
    d_chi_H (conjSubgroup π H) (fun τ => χ ((conjSubgroupEquiv π H).symm τ)) A =
      d_chi_H H χ (A.submatrix π π) := by
  unfold d_chi_H
  dsimp only
  have h1 : (conjSubgroupEquiv π H).symm 1 = 1 := map_one _
  rw [h1]
  congr 1
  refine (Fintype.sum_equiv (conjSubgroupEquiv π H).toEquiv _ _ fun σ => ?_).symm
  have hsymm : (conjSubgroupEquiv π H).symm ((conjSubgroupEquiv π H).toEquiv σ) = σ :=
    (conjSubgroupEquiv π H).symm_apply_apply σ
  rw [hsymm, permProd_submatrix]
  rfl

lemma d_chi_H_transpose {n : Type*} [DecidableEq n] [Fintype n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ) (A : Matrix n n ℂ) :
    d_chi_H H (fun σ => χ σ⁻¹) A = d_chi_H H χ Aᵀ := by
  unfold d_chi_H
  simp only [inv_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun σ => ?_
  simp only [Equiv.inv_apply]
  rw [permProd_transpose]
  rfl

/-- Transport a representation along a group isomorphism `e : G₂ ≃* G₁`. -/
def transportRep {G₁ G₂ V : Type*} [Group G₁] [Group G₂] [AddCommGroup V] [Module ℂ V]
    (e : G₂ ≃* G₁) (ρ : Representation ℂ G₁ V) : Representation ℂ G₂ V :=
  ρ.comp e.toMonoidHom

lemma transportRep_character {G₁ G₂ V : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : G₂ ≃* G₁) (ρ : Representation ℂ G₁ V) (g : G₂) :
    (transportRep e ρ).character g = ρ.character (e g) :=
  rfl

lemma transportRep_isIrreducible {G₁ G₂ V : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V] [Module ℂ V]
    (e : G₂ ≃* G₁) (ρ : Representation ℂ G₁ V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (transportRep e ρ) := by
  let iso : Subrepresentation (transportRep e ρ) ≃o Subrepresentation ρ :=
    { toFun := fun s => ⟨s.toSubmodule, fun g v hv => by
        have h := s.apply_mem_toSubmodule (e.symm g) hv
        simpa [transportRep] using h⟩
      invFun := fun s => ⟨s.toSubmodule, fun g v hv => s.apply_mem_toSubmodule (e g) hv⟩
      left_inv := fun s => by ext x; rfl
      right_inv := fun s => by ext x; rfl
      map_rel_iff' := by intro s₁ s₂; rfl }
  exact iso.isSimpleOrder_iff.mpr inferInstance

/-- Reduction of Lieb dominance along subgroup conjugation: if `conjSubgroup π H` satisfies
dominance for all irreducible representations on `V` and all PSD matrices, so does `H`. -/
theorem dominance_of_conjSubgroup {n : Type*} [DecidableEq n] [Fintype n]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Equiv.Perm n) (H : Subgroup (Equiv.Perm n))
    (hconj : ∀ (ρ' : Representation ℂ (conjSubgroup π H) V) [Representation.IsIrreducible ρ']
      {B : Matrix n n ℂ}, B.PosSemidef →
      (d_chi_H (conjSubgroup π H) ρ'.character B).re ≤ B.permanent.re)
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (d_chi_H H ρ.character A).re ≤ A.permanent.re := by
  let ρ' := transportRep (conjSubgroupEquiv π H).symm ρ
  have : Representation.IsIrreducible ρ' :=
    transportRep_isIrreducible (conjSubgroupEquiv π H).symm ρ
  let B : Matrix n n ℂ := A.submatrix (π⁻¹ : Equiv.Perm n) (π⁻¹ : Equiv.Perm n)
  have hB : B.PosSemidef := hA.submatrix (π⁻¹ : Equiv.Perm n)
  have hBA : B.submatrix π π = A := by
    ext i j
    simp [B]
  have hdom := hconj ρ' hB
  have heq : d_chi_H (conjSubgroup π H) ρ'.character B = d_chi_H H ρ.character A := by
    calc
      d_chi_H (conjSubgroup π H) ρ'.character B
          = d_chi_H H ρ.character (B.submatrix π π) := d_chi_H_conj π H ρ.character B
      _ = d_chi_H H ρ.character A := by rw [hBA]
  have hperm : B.permanent = A.permanent := permanent_submatrix_perm A π⁻¹
  rwa [heq, hperm] at hdom

/-! ## 3. Gram Factorization & General SOS Positivity Engine -/

lemma posSemidef_exists_gram {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ U : Matrix n n ℂ, A = Uᴴ * U := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨U, by simpa [Matrix.star_eq_conjTranspose] using hU⟩

lemma gram_entry_eq {n : Type*} [Fintype n] {A U : Matrix n n ℂ}
    (hU : A = Uᴴ * U) (i j : n) :
    A i j = ∑ t : n, star (U t i) * U t j := by
  rw [hU]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma star_gram_entry_eq {n : Type*} [Fintype n] {A U : Matrix n n ℂ}
    (hU : A = Uᴴ * U) (i j : n) :
    star (A i j) = A j i := by
  have hH : A.IsHermitian := by
    rw [hU]
    exact (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian
  exact hH.apply j i

lemma gram_entry_swap_eq {n : Type*} [Fintype n] {A U : Matrix n n ℂ}
    (hU : A = Uᴴ * U) (i j : n) :
    A j i = ∑ t : n, U t i * star (U t j) := by
  rw [gram_entry_eq hU j i]
  refine Finset.sum_congr rfl fun t _ => mul_comm _ _

lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  have : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.mul_re]
    ring
  rw [this]
  positivity

/-- Universal Gram sum-of-squares positivity: if `G a b = ∑ x, star (v a x) * v b x`, then
`0 ≤ (∑ a, ∑ b, star (c a) * c b * G a b).re`. -/
lemma gram_sos_term_nonneg {ι : Type*} [Fintype ι] {m : ℕ}
    (v : Fin m → ι → ℂ) (c : Fin m → ℂ) (G : Fin m → Fin m → ℂ)
    (hG : ∀ a b : Fin m, ∑ x : ι, star (v a x) * v b x = G a b) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * G a b).re := by
  have hexp :
      ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * G a b =
        ∑ x : ι, star (∑ a : Fin m, c a * v a x) * (∑ b : Fin m, c b * v b x) := by
    calc
      ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * G a b
          = ∑ a : Fin m, ∑ b : Fin m, ∑ x : ι,
              (star (c a) * star (v a x)) * (c b * v b x) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← hG a b, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ a : Fin m, ∑ x : ι, ∑ b : Fin m,
              (star (c a) * star (v a x)) * (c b * v b x) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ x : ι, ∑ a : Fin m, ∑ b : Fin m,
              (star (c a) * star (v a x)) * (c b * v b x) := Finset.sum_comm
      _ = ∑ x : ι, star (∑ a : Fin m, c a * v a x) * (∑ b : Fin m, c b * v b x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [star_mul']
  rw [hexp, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => re_star_mul_self_nonneg _

/-- Conjugacy-transported Gram SOS positivity: if `tbl` is realizable by Gram inner products on
all PSD matrices `B`, then for any permutation `g` and PSD matrix `A`,
`0 ≤ (∑ a, ∑ b, star (c a) * c b * permProd A (g * tbl a b * g⁻¹)).re`. -/
lemma gram_sos_conj_nonneg {n : Type*} [DecidableEq n] [Fintype n] {m : ℕ}
    (tbl : Fin m → Fin m → Equiv.Perm n)
    (hreal : ∀ {B : Matrix n n ℂ}, B.PosSemidef →
      ∀ c : Fin m → ℂ,
        0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * permProd B (tbl a b)).re)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (g : Equiv.Perm n) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * permProd A (g * tbl a b * g⁻¹)).re := by
  have h := hreal (hA.submatrix g) c
  simpa only [permProd_submatrix] using h

/-- Averaged Gram SOS positivity over a list of conjugating permutations `gs` with positive weight `w`. -/
lemma gram_sos_list_nonneg {n : Type*} [DecidableEq n] [Fintype n] {m : ℕ}
    (tbl : Fin m → Fin m → Equiv.Perm n)
    (hreal : ∀ {B : Matrix n n ℂ}, B.PosSemidef →
      ∀ c : Fin m → ℂ,
        0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * permProd B (tbl a b)).re)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (gs : List (Equiv.Perm n))
    (w : ℝ) (hw : 0 ≤ w) (c : Fin m → ℂ) :
    0 ≤ ((w : ℂ) * (gs.map fun g =>
      ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * permProd A (g * tbl a b * g⁻¹)).sum).re := by
  rw [Complex.re_ofReal_mul]
  refine mul_nonneg hw ?_
  have hsum_re : ∀ l : List ℂ, (∀ z ∈ l, 0 ≤ z.re) → 0 ≤ l.sum.re := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      simp only [List.sum_cons, Complex.add_re]
      exact add_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
  refine hsum_re _ ?_
  intro z hz
  rcases List.mem_map.mp hz with ⟨g, _, rfl⟩
  exact gram_sos_conj_nonneg tbl hreal hA g c

/-! ## 4. The Six Canonical Walled-Brauer Contraction Blocks -/

private lemma sum_prod_factor3 {ι : Type*} [Fintype ι] (c : ℂ) (f g h : ι → ℂ) :
    ∑ p1 : ι, ∑ p2 : ι, ∑ p3 : ι, c * f p1 * g p2 * h p3 =
      c * (∑ p1 : ι, f p1) * (∑ p2 : ι, g p2) * (∑ p3 : ι, h p3) := by
  calc
    ∑ p1 : ι, ∑ p2 : ι, ∑ p3 : ι, c * f p1 * g p2 * h p3
        = ∑ p1 : ι, ∑ p2 : ι, (c * f p1 * g p2) * ∑ p3 : ι, h p3 := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
            (Finset.mul_sum _ _ _).symm
    _ = ∑ p1 : ι, ((c * f p1) * ∑ p2 : ι, g p2) * ∑ p3 : ι, h p3 := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (c * ∑ p1 : ι, f p1) * (∑ p2 : ι, g p2) * ∑ p3 : ι, h p3 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_prod_factor2 {ι : Type*} [Fintype ι] (c : ℂ) (f g : ι → ℂ) :
    ∑ p1 : ι, ∑ p2 : ι, c * f p1 * g p2 =
      c * (∑ p1 : ι, f p1) * (∑ p2 : ι, g p2) := by
  calc
    ∑ p1 : ι, ∑ p2 : ι, c * f p1 * g p2
        = ∑ p1 : ι, (c * f p1) * ∑ p2 : ι, g p2 := by
          refine Finset.sum_congr rfl fun p1 _ => (Finset.mul_sum _ _ _).symm
    _ = (c * ∑ p1 : ι, f p1) * ∑ p2 : ι, g p2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Helper: `B32_2(0, 1)` Gram realization for any basis of permutations fixing `0` and `1`. -/
lemma wb5_B32_2_realizable {m : ℕ} (τ : Fin m → Equiv.Perm (Fin 5))
    (h0 : ∀ a, τ a 0 = 0) (h1 : ∀ a, τ a 1 = 1)
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (τ b * (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3) * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let s : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3
  let v : Fin m → Fin 5 → ℂ := fun a t => B 0 (τ a 2) * B 1 (τ a 3) * U t (τ a 4)
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ t : Fin 5, star (v a t) * v b t =
        B (τ a 2) 0 * B (τ a 3) 1 * B 0 (τ b 2) * B 1 (τ b 3) * B (τ a 4) (τ b 4) := by
    calc
      ∑ t : Fin 5, star (B 0 (τ a 2) * B 1 (τ a 3) * U t (τ a 4)) *
            (B 0 (τ b 2) * B 1 (τ b 3) * U t (τ b 4))
          = star (B 0 (τ a 2)) * star (B 1 (τ a 3)) * B 0 (τ b 2) * B 1 (τ b 3) *
              ∑ t : Fin 5, star (U t (τ a 4)) * U t (τ b 4) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [star_mul']
            ring
      _ = B (τ a 2) 0 * B (τ a 3) 1 * B 0 (τ b 2) * B 1 (τ b 3) * B (τ a 4) (τ b 4) := by
            rw [star_gram_entry_eq hU, star_gram_entry_eq hU, ← gram_entry_eq hU]
  rw [hsum]
  change _ = permProd B (τ b * s * (τ a)⁻¹)
  unfold permProd
  have hprod :
      ∏ i : Fin 5, B i ((τ b * s * (τ a)⁻¹) i) =
        ∏ r : Fin 5, B (τ a r) (τ b (s r)) := by
    refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
    simp
  rw [hprod, Fin.prod_univ_five]
  have hs0 : s 0 = 2 := by decide
  have hs1 : s 1 = 3 := by decide
  have hs2 : s 2 = 0 := by decide
  have hs3 : s 3 = 1 := by decide
  have hs4 : s 4 = 4 := by decide
  rw [hs0, hs1, hs2, hs3, hs4, h0 a, h1 a, h0 b, h1 b]
  ring

/-- Helper: `B32_1(0, 1)` Gram realization for any basis of permutations mapping `{0, 1}` to `{0, 1}`. -/
lemma wb5_B32_1_realizable {m : ℕ} (ai : Fin m → Fin 2) (τ : Fin m → Equiv.Perm (Fin 5))
    (h01 : ∀ a, (ai a = 0 → τ a 0 = 0 ∧ τ a 1 = 1) ∧ (ai a = 1 → τ a 0 = 1 ∧ τ a 1 = 0))
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (if ai a = ai b
        then τ b * Equiv.swap (0 : Fin 5) 2 * (τ a)⁻¹
        else τ b * Equiv.swap (1 : Fin 5) 2 * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let v : Fin m → Fin 5 × Fin 5 × Fin 5 → ℂ := fun a p =>
    B (τ a 0) (τ a 2) * U p.1 (τ a 3) * U p.2.1 (τ a 4) * star (U p.2.2 (τ a 1))
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ p : Fin 5 × Fin 5 × Fin 5, star (v a p) * v b p =
        B (τ a 2) (τ a 0) * B (τ b 0) (τ b 2) *
          B (τ a 3) (τ b 3) * B (τ a 4) (τ b 4) * B (τ b 1) (τ a 1) := by
    calc
      ∑ p : Fin 5 × Fin 5 × Fin 5, star (v a p) * v b p
          = ∑ p1 : Fin 5, ∑ p2 : Fin 5, ∑ p3 : Fin 5,
              (star (B (τ a 0) (τ a 2)) * B (τ b 0) (τ b 2)) *
                (star (U p1 (τ a 3)) * U p1 (τ b 3)) *
                (star (U p2 (τ a 4)) * U p2 (τ b 4)) *
                (U p3 (τ a 1) * star (U p3 (τ b 1))) := by
            simp only [Fintype.sum_prod_type, v, star_mul', star_star]
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
              Finset.sum_congr rfl fun p3 _ => by ring
      _ = (star (B (τ a 0) (τ a 2)) * B (τ b 0) (τ b 2)) *
            (∑ p1 : Fin 5, star (U p1 (τ a 3)) * U p1 (τ b 3)) *
            (∑ p2 : Fin 5, star (U p2 (τ a 4)) * U p2 (τ b 4)) *
            (∑ p3 : Fin 5, U p3 (τ a 1) * star (U p3 (τ b 1))) :=
            sum_prod_factor3 _ _ _ _
      _ = B (τ a 2) (τ a 0) * B (τ b 0) (τ b 2) *
            B (τ a 3) (τ b 3) * B (τ a 4) (τ b 4) * B (τ b 1) (τ a 1) := by
            rw [star_gram_entry_eq hU, ← gram_entry_eq hU, ← gram_entry_eq hU,
              ← gram_entry_swap_eq hU]
  rw [hsum]
  split_ifs with hab
  · have hpair : τ a 0 = τ b 0 ∧ τ a 1 = τ b 1 := by
      have ha := h01 a; have hb := h01 b
      rcases fin2_cases (ai a) with ha_i | ha_i
      · have hbi : ai b = 0 := by rw [← hab, ha_i]
        exact ⟨(ha.1 ha_i).1.trans (hb.1 hbi).1.symm, (ha.1 ha_i).2.trans (hb.1 hbi).2.symm⟩
      · have hbi : ai b = 1 := by rw [← hab, ha_i]
        exact ⟨(ha.2 ha_i).1.trans (hb.2 hbi).1.symm, (ha.2 ha_i).2.trans (hb.2 hbi).2.symm⟩
    let s : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 2
    change _ = permProd B (τ b * s * (τ a)⁻¹)
    unfold permProd
    have hprod :
        ∏ i : Fin 5, B i ((τ b * s * (τ a)⁻¹) i) =
          ∏ r : Fin 5, B (τ a r) (τ b (s r)) := by
      refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
      simp
    rw [hprod, Fin.prod_univ_five]
    have hs0 : s 0 = 2 := by decide
    have hs1 : s 1 = 1 := by decide
    have hs2 : s 2 = 0 := by decide
    have hs3 : s 3 = 3 := by decide
    have hs4 : s 4 = 4 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hpair.1, hpair.2]
    ring
  · have hswap : τ a 0 = τ b 1 ∧ τ a 1 = τ b 0 := by
      have ha := h01 a; have hb := h01 b
      rcases fin2_cases (ai a) with ha_i | ha_i <;>
        rcases fin2_cases (ai b) with hb_i | hb_i
      · exact (hab (ha_i.trans hb_i.symm)).elim
      · exact ⟨(ha.1 ha_i).1.trans (hb.2 hb_i).2.symm, (ha.1 ha_i).2.trans (hb.2 hb_i).1.symm⟩
      · exact ⟨(ha.2 ha_i).1.trans (hb.1 hb_i).2.symm, (ha.2 ha_i).2.trans (hb.1 hb_i).1.symm⟩
      · exact (hab (ha_i.trans hb_i.symm)).elim
    let s : Equiv.Perm (Fin 5) := Equiv.swap (1 : Fin 5) 2
    change _ = permProd B (τ b * s * (τ a)⁻¹)
    unfold permProd
    have hprod :
        ∏ i : Fin 5, B i ((τ b * s * (τ a)⁻¹) i) =
          ∏ r : Fin 5, B (τ a r) (τ b (s r)) := by
      refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
      simp
    rw [hprod, Fin.prod_univ_five]
    have hs0 : s 0 = 0 := by decide
    have hs1 : s 1 = 2 := by decide
    have hs2 : s 2 = 1 := by decide
    have hs3 : s 3 = 3 := by decide
    have hs4 : s 4 = 4 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hswap.1, hswap.2]
    ring

/-- Helper: `B41_1(0)` Gram realization for any basis of permutations fixing `0`. -/
lemma wb5_B41_1_realizable {m : ℕ} (τ : Fin m → Equiv.Perm (Fin 5))
    (h0 : ∀ a, τ a 0 = 0)
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (τ b * Equiv.swap (0 : Fin 5) 1 * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let s : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1
  let v : Fin m → Fin 5 × Fin 5 × Fin 5 → ℂ := fun a p =>
    B 0 (τ a 1) * U p.1 (τ a 2) * U p.2.1 (τ a 3) * U p.2.2 (τ a 4)
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ p : Fin 5 × Fin 5 × Fin 5, star (v a p) * v b p =
        B (τ a 1) 0 * B 0 (τ b 1) * B (τ a 2) (τ b 2) * B (τ a 3) (τ b 3) * B (τ a 4) (τ b 4) := by
    calc
      ∑ p : Fin 5 × Fin 5 × Fin 5, star (v a p) * v b p
          = ∑ p1 : Fin 5, ∑ p2 : Fin 5, ∑ p3 : Fin 5,
              (star (B 0 (τ a 1)) * B 0 (τ b 1)) *
                (star (U p1 (τ a 2)) * U p1 (τ b 2)) *
                (star (U p2 (τ a 3)) * U p2 (τ b 3)) *
                (star (U p3 (τ a 4)) * U p3 (τ b 4)) := by
            simp only [Fintype.sum_prod_type, v, star_mul']
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
              Finset.sum_congr rfl fun p3 _ => by ring
      _ = (star (B 0 (τ a 1)) * B 0 (τ b 1)) *
            (∑ p1 : Fin 5, star (U p1 (τ a 2)) * U p1 (τ b 2)) *
            (∑ p2 : Fin 5, star (U p2 (τ a 3)) * U p2 (τ b 3)) *
            (∑ p3 : Fin 5, star (U p3 (τ a 4)) * U p3 (τ b 4)) :=
            sum_prod_factor3 _ _ _ _
      _ = B (τ a 1) 0 * B 0 (τ b 1) *
            B (τ a 2) (τ b 2) * B (τ a 3) (τ b 3) * B (τ a 4) (τ b 4) := by
            rw [star_gram_entry_eq hU, ← gram_entry_eq hU, ← gram_entry_eq hU, ← gram_entry_eq hU]
  rw [hsum]
  change _ = permProd B (τ b * s * (τ a)⁻¹)
  unfold permProd
  have hprod :
      ∏ i : Fin 5, B i ((τ b * s * (τ a)⁻¹) i) =
        ∏ r : Fin 5, B (τ a r) (τ b (s r)) := by
    refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
    simp
  rw [hprod, Fin.prod_univ_five]
  have hs0 : s 0 = 1 := by decide
  have hs1 : s 1 = 0 := by decide
  have hs2 : s 2 = 2 := by decide
  have hs3 : s 3 = 3 := by decide
  have hs4 : s 4 = 4 := by decide
  rw [hs0, hs1, hs2, hs3, hs4, h0 a, h0 b]
  ring

/-- Helper: `B22_2(0, 1)` Gram realization for `n = 4`. -/
lemma wb4_B22_2_realizable {m : ℕ} (τ : Fin m → Equiv.Perm (Fin 4))
    (h0 : ∀ a, τ a 0 = 0) (h1 : ∀ a, τ a 1 = 1)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (τ b * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let s : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
  let v : Fin m → Unit → ℂ := fun a _ => B 0 (τ a 2) * B 1 (τ a 3)
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ t : Unit, star (v a t) * v b t =
        B (τ a 2) 0 * B (τ a 3) 1 * B 0 (τ b 2) * B 1 (τ b 3) := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, v, star_mul']
    rw [star_gram_entry_eq hU, star_gram_entry_eq hU]
    ring
  rw [hsum]
  change _ = permProd B (τ b * s * (τ a)⁻¹)
  unfold permProd
  have hprod :
      ∏ i : Fin 4, B i ((τ b * s * (τ a)⁻¹) i) =
        ∏ r : Fin 4, B (τ a r) (τ b (s r)) := by
    refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
    simp
  rw [hprod, Fin.prod_univ_four]
  have hs0 : s 0 = 2 := by decide
  have hs1 : s 1 = 3 := by decide
  have hs2 : s 2 = 0 := by decide
  have hs3 : s 3 = 1 := by decide
  rw [hs0, hs1, hs2, hs3, h0 a, h1 a, h0 b, h1 b]
  ring

/-- Helper: `B22_1(0, 1)` Gram realization for `n = 4`. -/
lemma wb4_B22_1_realizable {m : ℕ} (ai : Fin m → Fin 2) (τ : Fin m → Equiv.Perm (Fin 4))
    (h01 : ∀ a, (ai a = 0 → τ a 0 = 0 ∧ τ a 1 = 1) ∧ (ai a = 1 → τ a 0 = 1 ∧ τ a 1 = 0))
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (if ai a = ai b
        then τ b * Equiv.swap (0 : Fin 4) 2 * (τ a)⁻¹
        else τ b * Equiv.swap (1 : Fin 4) 2 * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let v : Fin m → Fin 4 × Fin 4 → ℂ := fun a p =>
    B (τ a 0) (τ a 2) * U p.1 (τ a 3) * star (U p.2 (τ a 1))
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ p : Fin 4 × Fin 4, star (v a p) * v b p =
        B (τ a 2) (τ a 0) * B (τ b 0) (τ b 2) * B (τ a 3) (τ b 3) * B (τ b 1) (τ a 1) := by
    calc
      ∑ p : Fin 4 × Fin 4, star (v a p) * v b p
          = ∑ p1 : Fin 4, ∑ p2 : Fin 4,
              (star (B (τ a 0) (τ a 2)) * B (τ b 0) (τ b 2)) *
                (star (U p1 (τ a 3)) * U p1 (τ b 3)) *
                (U p2 (τ a 1) * star (U p2 (τ b 1))) := by
            simp only [Fintype.sum_prod_type, v, star_mul', star_star]
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
      _ = (star (B (τ a 0) (τ a 2)) * B (τ b 0) (τ b 2)) *
            (∑ p1 : Fin 4, star (U p1 (τ a 3)) * U p1 (τ b 3)) *
            (∑ p2 : Fin 4, U p2 (τ a 1) * star (U p2 (τ b 1))) :=
            sum_prod_factor2 _ _ _
      _ = B (τ a 2) (τ a 0) * B (τ b 0) (τ b 2) * B (τ a 3) (τ b 3) * B (τ b 1) (τ a 1) := by
            rw [star_gram_entry_eq hU, ← gram_entry_eq hU, ← gram_entry_swap_eq hU]
  rw [hsum]
  split_ifs with hab
  · have hpair : τ a 0 = τ b 0 ∧ τ a 1 = τ b 1 := by
      have ha := h01 a; have hb := h01 b
      rcases fin2_cases (ai a) with ha_i | ha_i
      · have hbi : ai b = 0 := by rw [← hab, ha_i]
        exact ⟨(ha.1 ha_i).1.trans (hb.1 hbi).1.symm, (ha.1 ha_i).2.trans (hb.1 hbi).2.symm⟩
      · have hbi : ai b = 1 := by rw [← hab, ha_i]
        exact ⟨(ha.2 ha_i).1.trans (hb.2 hbi).1.symm, (ha.2 ha_i).2.trans (hb.2 hbi).2.symm⟩
    let s : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
    change _ = permProd B (τ b * s * (τ a)⁻¹)
    unfold permProd
    have hprod :
        ∏ i : Fin 4, B i ((τ b * s * (τ a)⁻¹) i) =
          ∏ r : Fin 4, B (τ a r) (τ b (s r)) := by
      refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
      simp
    rw [hprod, Fin.prod_univ_four]
    have hs0 : s 0 = 2 := by decide
    have hs1 : s 1 = 1 := by decide
    have hs2 : s 2 = 0 := by decide
    have hs3 : s 3 = 3 := by decide
    rw [hs0, hs1, hs2, hs3, hpair.1, hpair.2]
    ring
  · have hswap : τ a 0 = τ b 1 ∧ τ a 1 = τ b 0 := by
      have ha := h01 a; have hb := h01 b
      rcases fin2_cases (ai a) with ha_i | ha_i <;>
        rcases fin2_cases (ai b) with hb_i | hb_i
      · exact (hab (ha_i.trans hb_i.symm)).elim
      · exact ⟨(ha.1 ha_i).1.trans (hb.2 hb_i).2.symm, (ha.1 ha_i).2.trans (hb.2 hb_i).1.symm⟩
      · exact ⟨(ha.2 ha_i).1.trans (hb.1 hb_i).2.symm, (ha.2 ha_i).2.trans (hb.1 hb_i).1.symm⟩
      · exact (hab (ha_i.trans hb_i.symm)).elim
    let s : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
    change _ = permProd B (τ b * s * (τ a)⁻¹)
    unfold permProd
    have hprod :
        ∏ i : Fin 4, B i ((τ b * s * (τ a)⁻¹) i) =
          ∏ r : Fin 4, B (τ a r) (τ b (s r)) := by
      refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
      simp
    rw [hprod, Fin.prod_univ_four]
    have hs0 : s 0 = 0 := by decide
    have hs1 : s 1 = 2 := by decide
    have hs2 : s 2 = 1 := by decide
    have hs3 : s 3 = 3 := by decide
    rw [hs0, hs1, hs2, hs3, hswap.1, hswap.2]
    ring

/-- Helper: `B31_1(0)` Gram realization for `n = 4`. -/
lemma wb4_B31_1_realizable {m : ℕ} (τ : Fin m → Equiv.Perm (Fin 4))
    (h0 : ∀ a, τ a 0 = 0)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (c : Fin m → ℂ) :
    0 ≤ (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b *
      permProd B (τ b * Equiv.swap (0 : Fin 4) 1 * (τ a)⁻¹)).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hB
  let s : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1
  let v : Fin m → Fin 4 × Fin 4 → ℂ := fun a p =>
    B 0 (τ a 1) * U p.1 (τ a 2) * U p.2 (τ a 3)
  refine gram_sos_term_nonneg v c _ fun a b => ?_
  have hsum :
      ∑ p : Fin 4 × Fin 4, star (v a p) * v b p =
        B (τ a 1) 0 * B 0 (τ b 1) * B (τ a 2) (τ b 2) * B (τ a 3) (τ b 3) := by
    calc
      ∑ p : Fin 4 × Fin 4, star (v a p) * v b p
          = ∑ p1 : Fin 4, ∑ p2 : Fin 4,
              (star (B 0 (τ a 1)) * B 0 (τ b 1)) *
                (star (U p1 (τ a 2)) * U p1 (τ b 2)) *
                (star (U p2 (τ a 3)) * U p2 (τ b 3)) := by
            simp only [Fintype.sum_prod_type, v, star_mul']
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
      _ = (star (B 0 (τ a 1)) * B 0 (τ b 1)) *
            (∑ p1 : Fin 4, star (U p1 (τ a 2)) * U p1 (τ b 2)) *
            (∑ p2 : Fin 4, star (U p2 (τ a 3)) * U p2 (τ b 3)) :=
            sum_prod_factor2 _ _ _
      _ = B (τ a 1) 0 * B 0 (τ b 1) * B (τ a 2) (τ b 2) * B (τ a 3) (τ b 3) := by
            rw [star_gram_entry_eq hU, ← gram_entry_eq hU, ← gram_entry_eq hU]
  rw [hsum]
  change _ = permProd B (τ b * s * (τ a)⁻¹)
  unfold permProd
  have hprod :
      ∏ i : Fin 4, B i ((τ b * s * (τ a)⁻¹) i) =
        ∏ r : Fin 4, B (τ a r) (τ b (s r)) := by
    refine (Fintype.prod_equiv (τ a) _ _ fun r => ?_).symm
    simp
  rw [hprod, Fin.prod_univ_four]
  have hs0 : s 0 = 1 := by decide
  have hs1 : s 1 = 0 := by decide
  have hs2 : s 2 = 2 := by decide
  have hs3 : s 3 = 3 := by decide
  rw [hs0, hs1, hs2, hs3, h0 a, h0 b]
  ring

/-! ## 5. Schur's 1918 Nonnegativity Theorem for Unitary Representations -/

/-- **Schur's Theorem (1918):** For any subgroup `H ≤ S_n`, any unitary matrix representation
`M : H →* Matrix (Fin d) (Fin d) ℂ` (`(M g)ᴴ = M g⁻¹`), and any PSD matrix `A`,
`0 ≤ (∑ g : H, (M g).trace * permProd A g.1).re`. -/
theorem schur_unitary_nonneg {n : Type*} [DecidableEq n] [Fintype n] {d : ℕ}
    (H : Subgroup (Equiv.Perm n)) (M : H →* Matrix (Fin d) (Fin d) ℂ)
    (hunit : ∀ g : H, (M g)ᴴ = M g⁻¹)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ (∑ g : H, (M g).trace * permProd A g.1).re := by
  obtain ⟨U, hU⟩ := posSemidef_exists_gram hA
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by positivity
  suffices hmul :
      ((Fintype.card H : ℂ) * ∑ g : H, (M g).trace * permProd A g.1).re ≥ 0 by
    have hre : ((Fintype.card H : ℂ) * ∑ g : H, (M g).trace * permProd A g.1).re =
        (Fintype.card H : ℝ) * (∑ g : H, (M g).trace * permProd A g.1).re := by
      simp
    rw [hre] at hmul
    exact nonneg_of_mul_nonneg_right hmul hcard_pos
  have hid :
      ∑ a : Fin d, ∑ b : Fin d, ∑ r : n → n,
        star (∑ σ : H, M σ⁻¹ a b * ∏ i : n, U (r i) ((σ⁻¹ : H).1 i)) *
          (∑ τ : H, M τ⁻¹ a b * ∏ i : n, U (r i) ((τ⁻¹ : H).1 i)) =
      (Fintype.card H : ℂ) * ∑ g : H, (M g).trace * permProd A g.1 := by
    have hprod_sum : ∀ σ τ : H,
        ∑ r : n → n, (∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
            (∏ i : n, U (r i) ((τ⁻¹ : H).1 i)) =
          permProd A (τ⁻¹ * σ).1 := by
      intro σ τ
      calc
        ∑ r : n → n, (∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
              (∏ i : n, U (r i) ((τ⁻¹ : H).1 i))
            = ∑ r : n → n, ∏ i : n,
                (star (U (r i) ((σ⁻¹ : H).1 i)) * U (r i) ((τ⁻¹ : H).1 i)) := by
              refine Finset.sum_congr rfl fun r _ => (Finset.prod_mul_distrib).symm
        _ = ∏ i : n, ∑ t : n, star (U t ((σ⁻¹ : H).1 i)) * U t ((τ⁻¹ : H).1 i) :=
              (Fintype.prod_sum fun i t => star (U t ((σ⁻¹ : H).1 i)) * U t ((τ⁻¹ : H).1 i)).symm
        _ = ∏ i : n, A ((σ⁻¹ : H).1 i) ((τ⁻¹ : H).1 i) := by
              refine Finset.prod_congr rfl fun i _ => (gram_entry_eq hU _ _).symm
        _ = permProd A (τ⁻¹ * σ).1 := by
              unfold permProd
              refine Fintype.prod_equiv (σ⁻¹ : H).1 _ _ fun i => ?_
              simp [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    have hmat_sum : ∀ σ τ : H,
        ∑ a : Fin d, ∑ b : Fin d, star (M σ⁻¹ a b) * M τ⁻¹ a b = (M (τ⁻¹ * σ)).trace := by
      intro σ τ
      calc
        ∑ a : Fin d, ∑ b : Fin d, star (M σ⁻¹ a b) * M τ⁻¹ a b
            = ∑ b : Fin d, ∑ a : Fin d, (M σ⁻¹)ᴴ b a * M τ⁻¹ a b := by
              rw [Finset.sum_comm]
              rfl
        _ = ((M σ⁻¹)ᴴ * M τ⁻¹).trace := rfl
        _ = (M σ * M τ⁻¹).trace := by
              rw [hunit σ⁻¹, inv_inv]
        _ = (M τ⁻¹ * M σ).trace := Matrix.trace_mul_comm _ _
        _ = (M (τ⁻¹ * σ)).trace := by rw [← map_mul]
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ r : n → n,
          star (∑ σ : H, M σ⁻¹ a b * ∏ i : n, U (r i) ((σ⁻¹ : H).1 i)) *
            (∑ τ : H, M τ⁻¹ a b * ∏ i : n, U (r i) ((τ⁻¹ : H).1 i))
          = ∑ a : Fin d, ∑ b : Fin d, ∑ r : n → n, ∑ σ : H, ∑ τ : H,
              (star (M σ⁻¹ a b) * M τ⁻¹ a b) *
                ((∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
                 (∏ i : n, U (r i) ((τ⁻¹ : H).1 i))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun r _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, star_mul', star_prod]
            refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ σ : H, ∑ τ : H,
              (star (M σ⁻¹ a b) * M τ⁻¹ a b) *
                (∑ r : n → n, (∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
                 (∏ i : n, U (r i) ((τ⁻¹ : H).1 i))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ σ : H, ∑ τ : H,
            (∑ a : Fin d, ∑ b : Fin d, star (M σ⁻¹ a b) * M τ⁻¹ a b) *
            (∑ r : n → n, (∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
             (∏ i : n, U (r i) ((τ⁻¹ : H).1 i))) := by
            let P : H → H → ℂ := fun σ τ =>
              ∑ r : n → n, (∏ i : n, star (U (r i) ((σ⁻¹ : H).1 i))) *
                (∏ i : n, U (r i) ((τ⁻¹ : H).1 i))
            change ∑ a : Fin d, ∑ b : Fin d, ∑ σ : H, ∑ τ : H,
                (star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ =
              ∑ σ : H, ∑ τ : H, (∑ a : Fin d, ∑ b : Fin d, star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ
            calc
              ∑ a : Fin d, ∑ b : Fin d, ∑ σ : H, ∑ τ : H, (star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ
                  = ∑ a : Fin d, ∑ σ : H, ∑ τ : H, ∑ b : Fin d,
                      (star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
              _ = ∑ σ : H, ∑ τ : H, ∑ a : Fin d, ∑ b : Fin d,
                      (star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
              _ = ∑ σ : H, ∑ τ : H,
                      (∑ a : Fin d, ∑ b : Fin d, star (M σ⁻¹ a b) * M τ⁻¹ a b) * P σ τ := by
                    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ σ : H, ∑ τ : H, (M (τ⁻¹ * σ)).trace * permProd A (τ⁻¹ * σ).1 := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [hmat_sum σ τ, hprod_sum σ τ]
      _ = ∑ τ : H, ∑ σ : H, (M (τ⁻¹ * σ)).trace * permProd A (τ⁻¹ * σ).1 := Finset.sum_comm
      _ = ∑ _τ : H, ∑ g : H, (M g).trace * permProd A g.1 := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            exact Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun σ => rfl
      _ = (Fintype.card H : ℂ) * ∑ g : H, (M g).trace * permProd A g.1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hid, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun b _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => re_star_mul_self_nonneg _

/-- Schur's lemma for central elements: if `z` lies in the center of `G` and `ρ` is an irreducible
finite-dimensional complex representation, then `ρ z` acts as a scalar `c • id`. -/
lemma central_elem_eq_smul_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    {z : G} (hz : z ∈ Submonoid.center G) :
    ∃ c : ℂ, ρ z = c • LinearMap.id := by
  have hbij :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
  obtain ⟨c, hc⟩ := hbij.surjective (Representation.IntertwiningMap.centralMul ρ z hz)
  refine ⟨c, ?_⟩
  have hlin := congr_arg Representation.IntertwiningMap.toLinearMap hc
  have hone : (1 : Representation.IntertwiningMap ρ ρ).toLinearMap = LinearMap.id := rfl
  simpa [Representation.IntertwiningMap.centralMul,
    Representation.IntertwiningMap.algebraMap_apply, hone] using hlin.symm

/-- Every irreducible finite-dimensional complex representation has positive dimension. -/
lemma finrank_pos_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    0 < Module.finrank ℂ V := by
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    ext v
    simp [Subsingleton.elim v 0]
  exact Module.finrank_pos

/-- If `z` is a central involution (`z * z = 1`), then on any irreducible finite-dimensional complex
representation `ρ`, `ρ z = c • id` with `c = 1 ∨ c = -1`, and `ρ.character (z * g) = c * ρ.character g`. -/
lemma central_involution_character {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    {z : G} (hz : z ∈ Submonoid.center G) (hz2 : z * z = 1) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ (∀ g : G, ρ.character (z * g) = c * ρ.character g) ∧
      (ρ z = c • LinearMap.id) := by
  obtain ⟨c, hc⟩ := central_elem_eq_smul_of_isIrreducible ρ hz
  have hsq : (c * c) • (LinearMap.id : V →ₗ[ℂ] V) = LinearMap.id := by
    have h1 : ρ (z * z) = ρ z * ρ z := map_mul ρ z z
    rw [hz2, map_one, hc] at h1
    have h2 : (c • (LinearMap.id : V →ₗ[ℂ] V)) * (c • LinearMap.id) = (c * c) • LinearMap.id := by
      ext v; simp [mul_smul]
    rw [h2] at h1
    exact h1.symm
  have hpos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcc : c * c = 1 := by
    have hv' := congr_arg (fun f : V →ₗ[ℂ] V => f v) hsq
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv'
    have hsub : (c * c - 1) • v = 0 := by rw [sub_smul, one_smul, hv', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hv h0).elim
  have hc_pm : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.mp this with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  refine ⟨c, hc_pm, fun g => ?_, hc⟩
  simp only [Representation.character, map_mul, hc]
  have hmul : (c • (LinearMap.id : V →ₗ[ℂ] V)) * ρ g = c • ρ g := by
    ext v; simp
  rw [hmul, map_smul, smul_eq_mul]

/-! ## 6. Universal Irreducible Character Completeness Lemma -/

/-- Build a `Representation ℂ G (Fin d → ℂ)` from a group homomorphism into `Matrix (Fin d) (Fin d) ℂ`. -/
def repOfMatrixHom {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ G (Fin d → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)).toMonoidHom.comp M

lemma repOfMatrixHom_character {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (repOfMatrixHom M).character g = (M g).trace := by
  change LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' (M g)) = (M g).trace
  exact Matrix.trace_toLin'_eq (M g)

private lemma char_eq_rep_of_conj {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {k : ℕ} (cl : G → Fin k) (rep : Fin k → G)
    (h_conj : ∀ g : G, ∃ x : G, x * g * x⁻¹ = rep (cl g))
    (σ : Representation ℂ G W) (g : G) :
    σ.character g = σ.character (rep (cl g)) := by
  rcases h_conj g with ⟨x, hx⟩
  rw [← hx, Representation.char_conj]

private lemma char_inv_eq_rep_of_conj {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {k : ℕ} (cl : G → Fin k) (rep : Fin k → G)
    (h_conj : ∀ g : G, ∃ x : G, x * g * x⁻¹ = rep (cl g))
    (σ : Representation ℂ G W) (g : G) :
    σ.character g⁻¹ = σ.character (rep (cl g))⁻¹ := by
  rcases h_conj g with ⟨x, hx⟩
  have hx' : x * g⁻¹ * x⁻¹ = (rep (cl g))⁻¹ := by
    rw [← hx]
    group
  rw [← hx', Representation.char_conj]

/-- **Universal Irreducible Character Completeness:**
If a finite group `G` has `k` conjugacy classes represented by `rep : Fin k → G` (with class map
`cl : G → Fin k`) and `k` finite-dimensional representations `ρs : (i : Fin k) → Representation ℂ G (Fin (dims i) → ℂ)`
whose characters are orthonormal, then EVERY irreducible complex representation `ρ` of `G`
has `ρ.character = (ρs i₀).character` for some `i₀ : Fin k`. -/
theorem irrep_character_mem_of_orthonormal_reps
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (cl : G → Fin k) (rep : Fin k → G)
    (h_conj : ∀ g : G, ∃ x : G, x * g * x⁻¹ = rep (cl g))
    (dims : Fin k → ℕ)
    (ρs : (i : Fin k) → Representation ℂ G (Fin (dims i) → ℂ))
    (h_ortho : ∀ i j : Fin k,
      ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, (ρs i).character g * (ρs j).character g⁻¹ =
        if i = j then 1 else 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    ∃ i₀ : Fin k, ρ.character = (ρs i₀).character := by
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  have hcard_eq : (Nat.card G : ℂ) = (Fintype.card G : ℂ) := by
    rw [Nat.card_eq_fintype_card]
  let cSize : Fin k → ℂ := fun c => ((Finset.univ.filter fun g : G => cl g = c).card : ℂ)
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i c => (ρs i).character (rep c)
  let N : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun c j =>
    (Fintype.card G : ℂ)⁻¹ * cSize c * (ρs j).character (rep c)⁻¹
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.one_apply, M, N, Matrix.of_apply]
    have hpart :
        ∑ c : Fin k, (ρs i).character (rep c) *
            ((Fintype.card G : ℂ)⁻¹ * cSize c * (ρs j).character (rep c)⁻¹) =
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρs i).character g * (ρs j).character g⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hconst :
          ∑ g ∈ Finset.univ.filter (fun g : G => cl g = c),
            (ρs i).character g * (ρs j).character g⁻¹ =
          cSize c * ((ρs i).character (rep c) * (ρs j).character (rep c)⁻¹) := by
        calc
          ∑ g ∈ Finset.univ.filter (fun g : G => cl g = c),
              (ρs i).character g * (ρs j).character g⁻¹
              = ∑ _g ∈ Finset.univ.filter (fun g : G => cl g = c),
                  ((ρs i).character (rep c) * (ρs j).character (rep c)⁻¹) := by
                refine Finset.sum_congr rfl fun g hg => ?_
                have hgc : cl g = c := (Finset.mem_filter.mp hg).2
                rw [char_eq_rep_of_conj cl rep h_conj (ρs i) g,
                  char_inv_eq_rep_of_conj cl rep h_conj (ρs j) g, hgc]
          _ = cSize c * ((ρs i).character (rep c) * (ρs j).character (rep c)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      ring
    rw [hpart, h_ortho i j]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let m : Fin k → ℕ := fun j => Module.finrank ℂ (Representation.IntertwiningMap (ρs j) ρ)
  let v : Fin k → ℂ := fun c => ρ.character (rep c)
  have hvN : v ᵥ* N = fun j => (m j : ℂ) := by
    ext j
    simp only [vecMul, dotProduct, v, N, Matrix.of_apply]
    have hpart :
        ∑ c : Fin k, ρ.character (rep c) *
            ((Fintype.card G : ℂ)⁻¹ * cSize c * (ρs j).character (rep c)⁻¹) =
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * (ρs j).character g⁻¹ := by
      rw [hcard_eq, ← Finset.sum_fiberwise_of_maps_to (g := cl) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hconst :
          ∑ g ∈ Finset.univ.filter (fun g : G => cl g = c),
            ρ.character g * (ρs j).character g⁻¹ =
          cSize c * (ρ.character (rep c) * (ρs j).character (rep c)⁻¹) := by
        calc
          ∑ g ∈ Finset.univ.filter (fun g : G => cl g = c),
              ρ.character g * (ρs j).character g⁻¹
              = ∑ _g ∈ Finset.univ.filter (fun g : G => cl g = c),
                  (ρ.character (rep c) * (ρs j).character (rep c)⁻¹) := by
                refine Finset.sum_congr rfl fun g hg => ?_
                have hgc : cl g = c := (Finset.mem_filter.mp hg).2
                rw [char_eq_rep_of_conj cl rep h_conj ρ g,
                  char_inv_eq_rep_of_conj cl rep h_conj (ρs j) g, hgc]
          _ = cSize c * (ρ.character (rep c) * (ρs j).character (rep c)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      ring
    rw [hpart]
    exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ρs j) ρ
  have hexp_rep : ∀ c : Fin k, ρ.character (rep c) = ∑ j : Fin k, (m j : ℂ) * (ρs j).character (rep c) := by
    intro c
    have h := congr_fun (by rw [← hvN, Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one] :
      (fun j => (m j : ℂ)) ᵥ* M = v) c
    simpa [vecMul, dotProduct, M, v] using h.symm
  have hexp : ∀ g : G, ρ.character g = ∑ j : Fin k, (m j : ℂ) * (ρs j).character g := by
    intro g
    rw [char_eq_rep_of_conj cl rep h_conj ρ g, hexp_rep (cl g)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [char_eq_rep_of_conj cl rep h_conj (ρs j) g]
  have hnorm_one : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1 := by
    have h := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h
    simpa using h
  have hsum_sq_complex : ((∑ i : Fin k, m i * m i : ℕ) : ℂ) = 1 := by
    rw [← hnorm_one, hcard_eq]
    calc
      ((∑ i : Fin k, m i * m i : ℕ) : ℂ)
          = ∑ i : Fin k, ∑ j : Fin k, (m i : ℂ) * (m j : ℂ) * (if i = j then (1 : ℂ) else 0) := by
            simp [Nat.cast_sum, Nat.cast_mul]
      _ = ∑ i : Fin k, ∑ j : Fin k, (m i : ℂ) * (m j : ℂ) *
            ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρs i).character g * (ρs j).character g⁻¹) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [h_ortho i j]
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G,
            (∑ i : Fin k, (m i : ℂ) * (ρs i).character g) *
            (∑ j : Fin k, (m j : ℂ) * (ρs j).character g⁻¹) := by
            rw [Finset.mul_sum]
            have hswap :
                ∑ g : G, (Fintype.card G : ℂ)⁻¹ *
                    ((∑ i : Fin k, (m i : ℂ) * (ρs i).character g) *
                     (∑ j : Fin k, (m j : ℂ) * (ρs j).character g⁻¹)) =
                ∑ i : Fin k, ∑ j : Fin k, (m i : ℂ) * (m j : ℂ) *
                    ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρs i).character g * (ρs j).character g⁻¹) := by
              calc
                ∑ g : G, (Fintype.card G : ℂ)⁻¹ *
                    ((∑ i : Fin k, (m i : ℂ) * (ρs i).character g) *
                     (∑ j : Fin k, (m j : ℂ) * (ρs j).character g⁻¹))
                    = ∑ g : G, ∑ i : Fin k, ∑ j : Fin k,
                        (m i : ℂ) * (m j : ℂ) *
                          ((Fintype.card G : ℂ)⁻¹ * ((ρs i).character g * (ρs j).character g⁻¹)) := by
                      refine Finset.sum_congr rfl fun g _ => ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
                _ = ∑ i : Fin k, ∑ j : Fin k, ∑ g : G,
                        (m i : ℂ) * (m j : ℂ) *
                          ((Fintype.card G : ℂ)⁻¹ * ((ρs i).character g * (ρs j).character g⁻¹)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ i : Fin k, ∑ j : Fin k, (m i : ℂ) * (m j : ℂ) *
                        ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρs i).character g * (ρs j).character g⁻¹) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
            exact hswap.symm
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ := by
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← hexp g, ← hexp g⁻¹]
  have hsum_sq : ∑ i : Fin k, m i * m i = 1 := by
    exact_mod_cast hsum_sq_complex
  have hex : ∃ i₀ : Fin k, m i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin k, m i * m i = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hle : m i₀ * m i₀ ≤ 1 := by
    rw [← hsum_sq]
    exact Finset.single_le_sum (f := fun i => m i * m i) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i₀)
  have hge1 : 1 ≤ m i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
  have hmi₀ : m i₀ = 1 := by nlinarith
  have hother : ∀ j : Fin k, j ≠ i₀ → m j = 0 := by
    intro j hj
    have hpair : m i₀ * m i₀ + m j * m j ≤ 1 := by
      rw [← hsum_sq]
      have hsub : ({i₀, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i => m i * m i) hsub
      rwa [Finset.sum_pair hj.symm] at this
    nlinarith
  refine ⟨i₀, ?_⟩
  funext g
  rw [hexp g, Finset.sum_eq_single i₀]
  · simp [hmi₀]
  · intro j _ hj
    simp [hother j hj]
  · intro h
    exact (h (Finset.mem_univ i₀)).elim

end LiebOrder5
