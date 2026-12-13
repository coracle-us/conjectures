import CutFour.Dominance.Algebra

/-! Every inverse image of a phase vector satisfies the polygon inequalities. -/

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace CutDominance

lemma sum_zero_bound {f : Ix → ℂ} (hf : ∑ j, f j = 0) (i : Ix) :
    ‖f i‖ ≤ ∑ j ∈ univ.erase i, ‖f j‖ := by
  have h := sum_erase_add univ f (mem_univ i)
  rw [hf] at h
  have he := eq_neg_of_add_eq_zero_left h
  rw [← norm_neg, ← he]
  exact norm_sum_le _ _

lemma kernel_polygon {R : Mat} (hR : R.PosSemidef) {p : Vec} (hp : R *ᵥ p = 0)
    {d : ℂ} (hd : ∀ i, R i i = d) (hdp : 0 < d.re) (i : Ix) :
    ‖p i‖ ≤ ∑ j ∈ univ.erase i, ‖p j‖ := by
  have hd0 : 0 ≤ d := by rw [← hd i]; exact hR.diag_nonneg
  have hsum : ∑ j, R i j * p j = 0 := congrFun hp i
  have h := sum_zero_bound hsum i
  rw [norm_mul, hd, norm_nonneg_complex hd0] at h
  apply le_of_mul_le_mul_left _ hdp
  rw [Finset.mul_sum]
  refine h.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply le_of_sq_le_sq _ hdp.le
  simpa only [hd, pow_two] using entry_sq hR i j

/-- The metric inverse sends every phase vector to admissible side lengths. -/
theorem polygon_bound (C K : Mat) (hC : C.PosDef) (hd : ∀ i, C i i = 1)
    (hK : K = C⁻¹) (x : Vec) (hx : ∀ i, ‖x i‖ = 1) (i : Ix) :
    ‖(K *ᵥ x) i‖ ≤ ∑ j ∈ univ.erase i, ‖(K *ᵥ x) j‖ := by
  let p := K *ᵥ x
  have hp : C *ᵥ p = x := by
    rw [show p = K *ᵥ x from rfl, mulVec_mulVec, (inv_id hC hK).1, one_mulVec]
  let t := star p ⬝ᵥ x
  let R := t • C - vecMulVec x (star x)
  have hR : R.PosSemidef := residual_psd hC.posSemidef hp
  have hdiag (j : Ix) : R j j = t - 1 := by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, hd, smul_eq_mul, mul_one,
      vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj', hx,
      Complex.ofReal_one, one_pow]
  have hker : R *ᵥ p = 0 := by
    have hdot : star x ⬝ᵥ p = t := by
      rw [show t = star p ⬝ᵥ x from rfl, ← hp, dot_swap hC.isHermitian]
    rw [show R = t • C - vecMulVec x (star x) from rfl, sub_mulVec,
      smul_mulVec, vec_outer, hp, hdot, sub_self]
  have hd0 : 0 ≤ t - 1 := by rw [← hdiag i]; exact hR.diag_nonneg
  have hpos : 0 < (t - 1).re := by
    by_contra! hnot
    have hz := le_antisymm hnot (Complex.nonneg_iff.mp hd0).1
    have ht : t = 1 := sub_eq_zero.mp ((coe_re hd0).symm.trans (by rw [hz]; rfl))
    have h := entry_sq hR 0 1
    rw [hdiag, hdiag, hz, mul_zero] at h
    have hr : R 0 1 = 0 := norm_eq_zero.mp <|
      le_antisymm (by nlinarith [norm_nonneg (R 0 1)]) (norm_nonneg _)
    simp only [R, ht, one_smul, Matrix.sub_apply, vecMulVec_apply, Pi.star_apply,
      sub_eq_zero] at hr
    have hlt := entry_lt_one hC hd (i := 0) (j := 1) (by decide)
    rw [hr, norm_mul, norm_star, hx, hx, one_mul] at hlt
    exact lt_irrefl _ hlt
  exact kernel_polygon hR hker hdiag hpos i

end CutDominance
