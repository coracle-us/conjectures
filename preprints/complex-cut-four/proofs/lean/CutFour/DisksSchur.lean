import CutFour.DisksDefs

/-! # A positive scalar pivot in the last row -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def schur (M : Sq (n+1)) (r : ℝ) : Sq n :=
  Matrix.of fun i j ↦ M i.castSucc j.castSucc -
    M i.castSucc (Fin.last n) * M (Fin.last n) j.castSucc / (r : ℂ)

theorem pivot {M : Sq (n+1)} (hm : M.IsHermitian) {r : ℝ} (hr : 0 < r)
    (he : M (Fin.last n) (Fin.last n) = (r : ℂ)) :
    (M.PosSemidef ↔ (schur M r).PosSemidef) ∧ M.det = (r : ℂ) * (schur M r).det := by
  let U := M.submatrix Fin.castSucc Fin.castSucc
  let V : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ M i.castSucc (Fin.last n)
  let W : Sq 1 := !![(r : ℂ)]
  have hw : W.PosDef := by
    have hx : W = Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℂ)) := by
      ext i j
      fin_cases i; fin_cases j; rfl
    rw [hx]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hr,rfl⟩
  let : Invertible W := hw.isUnit.invertible
  have hw' : W⁻¹ = !![(r : ℂ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply,Fintype.sum_subsingleton _ 0]
    exact mul_inv_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  have hb : M.submatrix e e = Matrix.fromBlocks U V Vᴴ W := by
    ext (i|i) (j|j)
    · rfl
    · fin_cases j
      rfl
    · fin_cases i
      exact (hm.apply (Fin.last n) j.castSucc).symm
    · fin_cases i; fin_cases j
      exact he
  have hs : U - V * W⁻¹ * Vᴴ = schur M r := by
    rw [hw']
    ext i j
    rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_subsingleton _ 0,Matrix.mul_apply,
      Fintype.sum_subsingleton _ 0,Matrix.conjTranspose_apply]
    change M i.castSucc j.castSucc -
      M i.castSucc (Fin.last n) * (r : ℂ)⁻¹ * star (M j.castSucc (Fin.last n)) = _
    rw [hm.apply,schur,Matrix.of_apply,div_eq_mul_inv,mul_right_comm _ (r : ℂ)⁻¹]
  constructor
  · rw [← Matrix.posSemidef_submatrix_equiv e,hb,Matrix.PosDef.fromBlocks₂₂ U V hw,hs]
  · rw [← Matrix.det_submatrix_equiv_self e M,hb,Matrix.det_fromBlocks₂₂,
      Matrix.invOf_eq_nonsing_inv, hs, Matrix.det_fin_one]
    rfl

theorem pivot_pd {M : Sq (n+1)} (hm : M.IsHermitian) {r : ℝ} (hr : 0 < r)
    (he : M (Fin.last n) (Fin.last n) = (r : ℂ)) :
    M.PosDef ↔ (schur M r).PosDef := by
  obtain ⟨hp,hd⟩ := pivot hm hr he
  have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro h
    exact (hp.mp h.posSemidef).posDef_iff_det_ne_zero.mpr fun hz ↦
      h.det_pos.ne' (hd.trans (by rw [hz,mul_zero]))
  · intro h
    exact (hp.mpr h.posSemidef).posDef_iff_det_ne_zero.mpr
      (hd.trans_ne (mul_ne_zero hne h.det_pos.ne'))

end
end CutDisks
