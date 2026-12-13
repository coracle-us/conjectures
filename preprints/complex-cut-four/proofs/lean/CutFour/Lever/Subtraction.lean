import CutFour.Lever.Cost
import Mathlib.Tactic.Linarith

/-!
## Maximal rank-one subtraction

For a supported vector x, its positive quadratic cost is the reciprocal of
the greatest admissible subtraction weight. An inverse-orthogonal second
vector retains both its support and its original cost.
-/

open Matrix
open scoped ComplexOrder

namespace CutLever

variable {ι : Type*} [Fintype ι]

lemma outer_vec (x y : ι → ℂ) : vecMulVec x (star x) *ᵥ y = (star x ⬝ᵥ y) • x := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  exact mul_comm _ _

lemma gram_det_nonneg {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (u v : ι → ℂ) :
    0 ≤ (star u ⬝ᵥ C *ᵥ u) * (star v ⬝ᵥ C *ᵥ v) -
      (star u ⬝ᵥ C *ᵥ v) * (star v ⬝ᵥ C *ᵥ u) := by
  let b : Fin 2 → ι → ℂ := ![u,v]
  let B : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => b j i
  have h := (hC.conjTranspose_mul_mul_same B).det_nonneg
  have he (i j : Fin 2) : (Bᴴ * C * B) i j = star (b i) ⬝ᵥ C *ᵥ b j := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, of_apply,
      dotProduct, mulVec, Pi.star_apply]
  rw [det_fin_two, he, he, he, he] at h
  exact h

variable [DecidableEq ι]

lemma solve_dot (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    {y : ι → ℂ} (hy : C *ᵥ y = x) : star y ⬝ᵥ x = (cost C x : ℂ) := by
  rw [← cost_dot C x hC hy, ← hy, dot_swap hC.isHermitian]

lemma scaled_psd (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hm : ∃ y, C *ᵥ y = x) : (cost C x • C - vecMulVec x (star x)).PosSemidef := by
  obtain ⟨u, hu⟩ := hm
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (hC.isHermitian.smul (show IsSelfAdjoint (cost C x) from rfl)).sub
      (posSemidef_vecMulVec_self_star x).isHermitian
  intro v
  rw [sub_mulVec, smul_mulVec, outer_vec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    Complex.real_smul, smul_eq_mul, ← solve_dot C x hC hu, ← hu, dot_swap hC.isHermitian]
  exact gram_det_nonneg hC u v

theorem sub_psd (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) :
    (C - (cost C x)⁻¹ • vecMulVec x (star x)).PosSemidef := by
  have hp := cost_pos C x hC hx hm
  have h := (scaled_psd C x hC hm).smul (inv_nonneg.mpr hp.le)
  rw [smul_sub, inv_smul_smul₀ hp.ne'] at h
  exact h

theorem sub_psd_of_le (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) {t : ℝ} (ht : t ≤ (cost C x)⁻¹) :
    (C - t • vecMulVec x (star x)).PosSemidef := by
  have h := (sub_psd C x hC hx hm).add
    ((posSemidef_vecMulVec_self_star x).smul (sub_nonneg.mpr ht))
  rw [sub_smul, sub_add_sub_cancel] at h
  exact h

theorem sub_psd_iff (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) (t : ℝ) :
    (C - t • vecMulVec x (star x)).PosSemidef ↔ t ≤ (cost C x)⁻¹ := by
  refine ⟨?_, sub_psd_of_le C x hC hx hm⟩
  intro hs
  have hc := cost_pos C x hC hx hm
  obtain ⟨u,hu⟩ := hm
  have h := hs.dotProduct_mulVec_nonneg u
  rw [sub_mulVec, smul_mulVec, outer_vec, hu, cost_dot C x hC hu, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, solve_dot C x hC hu, Complex.real_smul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h
  have hr := (Complex.nonneg_iff.mp h).1
  rw [Complex.ofReal_re] at hr
  apply le_of_mul_le_mul_right _ hc
  rw [inv_mul_cancel₀ hc.ne']
  exact le_of_mul_le_mul_right (by rw [one_mul, mul_assoc]; exact sub_nonneg.mp hr) hc

lemma sub_annihilates (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) {y : ι → ℂ} (hy : C *ᵥ y = x) :
    (C - (cost C x)⁻¹ • vecMulVec x (star x)) *ᵥ y = 0 := by
  have hp := cost_pos C x hC hx ⟨y,hy⟩
  rw [sub_mulVec, smul_mulVec, outer_vec, cost_dot C x hC hy, hy]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),
    one_mul, sub_self, Pi.zero_apply]

/-- The old inverse gives a solution even after subtracting the first term. -/
lemma second_solve (C : Matrix ι ι ℂ) (x y : ι → ℂ) (hC : C.PosDef)
    (ho : star (C⁻¹ *ᵥ x) ⬝ᵥ y = 0) (t : ℝ) :
    (C - t • vecMulVec x (star x)) *ᵥ C⁻¹ *ᵥ y = y := by
  rw [sub_mulVec, smul_mulVec, outer_vec, inv_solve C y hC,
    ← dot_swap hC.inv.isHermitian, ho, zero_smul, smul_zero, sub_zero]

theorem second_step (C : Matrix ι ι ℂ) (x y : ι → ℂ) (hC : C.PosDef)
    (hx : x ≠ 0) (_hy : y ≠ 0) (ho : star (C⁻¹ *ᵥ x) ⬝ᵥ y = 0) :
    (∃ z, (C - (cost C x)⁻¹ • vecMulVec x (star x)) *ᵥ z = y) ∧
      cost (C - (cost C x)⁻¹ • vecMulVec x (star x)) y = cost C y := by
  have hs := second_solve C x y hC ho (cost C x)⁻¹
  have hp := sub_psd C x hC.posSemidef hx ⟨_, inv_solve C x hC⟩
  exact ⟨⟨_,hs⟩, (cost_eq_of_solve _ y hp hs).trans (cost_eq_inv C y hC).symm⟩

end CutLever
