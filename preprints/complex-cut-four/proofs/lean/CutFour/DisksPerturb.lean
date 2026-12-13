import CutFour.DisksDefs

/-! # Stability of finite positive definite matrices under Hermitian perturbations -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate
open Topology

variable {J : Type} [Fintype J]

private theorem pd_of_sphere {M : Matrix J J ℂ} (hh : M.IsHermitian)
    (h : ∀ x : J → ℂ, ‖x‖ = 1 → 0 < (star x ⬝ᵥ M *ᵥ x).re) : M.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hh
  intro x hx
  apply Complex.pos_iff.mpr
  refine ⟨?_, (hh.im_star_dotProduct_mulVec_self x).symm⟩
  have hr : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hn : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hh' := h _ hn
  rw [Matrix.mulVec_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh' hr.le) hr.le

theorem subtract_small (C X : Matrix J J ℂ) (hp : C.PosDef) (hx : X.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (C - t • X).PosDef := by
  let S := Metric.sphere (0 : J → ℂ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q (z : ℝ × S) := (star z.2.val ⬝ᵥ (C - z.1 • X) *ᵥ z.2.val).re
  have ha (i : J) : Continuous (fun z : ℝ × S ↦ z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hq : Continuous q := by
    simp only [q, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def, Matrix.sub_apply,
      Matrix.smul_apply]
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro i _
    apply (Complex.continuous_conj.comp (ha i)).mul
    apply continuous_finsetSum
    intro j _
    exact (continuous_const.sub (continuous_fst.smul continuous_const)).mul (ha j)
  let bad := Prod.fst '' {z | q z ≤ 0}
  have hc : IsClosed bad := isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have hn : (0 : ℝ) ∉ bad := by
    rintro ⟨⟨t,x⟩,h,he⟩
    change t = 0 at he
    subst t
    have hnorm : ‖x.val‖ = 1 := by simp [S]
    have hne : x.val ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
    have he' : 0 < q (0,x) := by
      simpa [q] using (Complex.pos_iff.mp (hp.dotProduct_mulVec_pos hne)).1
    exact he'.not_ge h
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with t ht
  apply pd_of_sphere (hp.isHermitian.sub (hx.smul (star_trivial t)))
  intro x hnorm
  have hs : x ∈ S := by simpa [S,Metric.mem_sphere] using hnorm
  exact lt_of_not_ge fun h ↦ ht ⟨(t,⟨x,hs⟩),h,rfl⟩

end CutDisks
