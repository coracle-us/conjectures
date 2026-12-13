import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Matrix facts for inverse-orthogonal pairs of phases. -/

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace CutDominance

abbrev Ix := Fin 4
abbrev Mat := Matrix Ix Ix ℂ
abbrev Vec := Ix → ℂ

lemma inv_id {C K : Mat} (hC : C.PosDef) (hK : K = C⁻¹) : C * K = 1 ∧ K * C = 1 := by
  rw [hK]
  have hu := (isUnit_iff_isUnit_det C).mp hC.isUnit
  exact ⟨mul_nonsing_inv C hu, nonsing_inv_mul C hu⟩

lemma coe_re {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp hz).2

lemma norm_nonneg_complex {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  conv_lhs => rw [← coe_re hz]
  exact Complex.norm_of_nonneg (Complex.nonneg_iff.mp hz).1

lemma two_minor {C : Mat} (hC : C.PosSemidef) (i j : Ix) :
    C i j * C j i ≤ C i i * C j j := by
  have h := (hC.submatrix ![i,j]).det_nonneg
  rw [det_fin_two] at h
  exact sub_nonneg.mp h

lemma entry_sq {C : Mat} (hC : C.PosSemidef) (i j : Ix) :
    ‖C i j‖ ^ 2 ≤ (C i i).re * (C j j).re := by
  have h := two_minor hC i j
  rw [← hC.isHermitian.apply j i, Complex.star_def, Complex.mul_conj'] at h
  have hi : 0 ≤ C i i := hC.diag_nonneg
  have hj : 0 ≤ C j j := hC.diag_nonneg
  have hr := (Complex.le_def.mp h).1
  simpa [← Complex.ofReal_pow, Complex.mul_re, ← (Complex.nonneg_iff.mp hi).2,
    ← (Complex.nonneg_iff.mp hj).2] using hr

lemma entry_le_one {C : Mat} (hC : C.PosSemidef) (hd : ∀ i, C i i = 1) (i j : Ix) :
    ‖C i j‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  simpa [hd] using entry_sq hC i j

lemma entry_lt_one {C : Mat} (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    {i j : Ix} (hij : i ≠ j) : ‖C i j‖ < 1 := by
  have hin : Function.Injective (![i,j] : Fin 2 → Ix) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij]
  have h := (hC.submatrix hin).det_pos
  rw [det_fin_two] at h
  change 0 < C i i * C j j - C i j * C j i at h
  rw [hd, hd, ← hC.isHermitian.apply j i, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow] at h
  have hr := (Complex.pos_iff.mp h).1
  simp only [one_mul, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hr
  nlinarith [norm_nonneg (C i j)]

lemma gram_minor {C : Mat} (hC : C.PosSemidef) (u v : Vec) :
    0 ≤ (star u ⬝ᵥ C *ᵥ u) * (star v ⬝ᵥ C *ᵥ v) -
      (star u ⬝ᵥ C *ᵥ v) * (star v ⬝ᵥ C *ᵥ u) := by
  let b : Fin 2 → Vec := ![u,v]
  let B : Matrix Ix (Fin 2) ℂ := Matrix.of fun i j => b j i
  have h := (hC.conjTranspose_mul_mul_same B).det_nonneg
  have he (i j : Fin 2) : (Bᴴ * C * B) i j = star (b i) ⬝ᵥ C *ᵥ b j := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, of_apply,
      dotProduct, mulVec, Pi.star_apply]
  rw [det_fin_two, he, he, he, he] at h
  exact h

lemma vec_outer (x y : Vec) : vecMulVec x (star x) *ᵥ y = (star x ⬝ᵥ y) • x := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  exact mul_comm _ _

lemma dot_swap {C : Mat} (hC : C.IsHermitian) (u v : Vec) :
    star (C *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ C *ᵥ v := by
  rw [star_mulVec, hC.eq, ← dotProduct_mulVec]

/-- A scaled rank-one subtraction, with no division by its quadratic coefficient. -/
lemma residual_psd {C : Mat} (hC : C.PosSemidef) {p x : Vec} (hp : C *ᵥ p = x) :
    ((star p ⬝ᵥ x) • C - vecMulVec x (star x)).PosSemidef := by
  have ht : 0 ≤ star p ⬝ᵥ x := hp ▸ hC.dotProduct_mulVec_nonneg p
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (hC.isHermitian.smul (IsSelfAdjoint.of_nonneg ht)).sub
      (posSemidef_vecMulVec_self_star x).isHermitian
  intro v
  rw [sub_mulVec, smul_mulVec, vec_outer, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← hp, dot_swap hC.isHermitian]
  exact gram_minor hC p v

end CutDominance
