import CutFour.DisksTriple

/-! # A triple imposes a disk, and two disks intersect exactly at the sum bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

variable {a b c : ℝ} {u v : ℂ}

private theorem residuals (hc : 0 < c) (a b : ℝ) (u v : ℂ) :
    a - ‖u‖ ^ 2 / c = (a*c - ‖u‖ ^ 2) / c ∧
    b - ‖v‖ ^ 2 / c = (c*b - ‖v‖ ^ 2) / c := by
  rw [sub_div,sub_div,mul_div_cancel_right₀ _ hc.ne',mul_div_cancel_left₀ _ hc.ne']
  exact ⟨rfl,rfl⟩

theorem disk (hc : 0 < c) (hu : 0 ≤ a*c - ‖u‖ ^ 2) (hv : 0 ≤ c*b - ‖v‖ ^ 2) (z : ℂ) :
    (triple a b c u v z).PosSemidef ↔
      ‖z - u*v/c‖ ≤ Real.sqrt ((a*c - ‖u‖ ^ 2)*(c*b - ‖v‖ ^ 2)) / c := by
  obtain ⟨e₁,e₂⟩ := residuals hc a b u v
  rw [triple_iff _ _ _ _ _ _ hc,two_iff,e₁,e₂,
    and_iff_right (div_nonneg hu hc.le),and_iff_right (div_nonneg hv hc.le),
    ← sq_le_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hc.le),
    div_pow,Real.sq_sqrt (mul_nonneg hu hv),div_mul_div_comm,pow_two c]

theorem open_disk (hc : 0 < c) (hu : 0 < a*c - ‖u‖ ^ 2) (hv : 0 < c*b - ‖v‖ ^ 2) (z : ℂ) :
    (triple a b c u v z).PosDef ↔
      ‖z - u*v/c‖ < Real.sqrt ((a*c - ‖u‖ ^ 2)*(c*b - ‖v‖ ^ 2)) / c := by
  obtain ⟨e₁,e₂⟩ := residuals hc a b u v
  rw [triple_pd_iff _ _ _ _ _ _ hc,two_pd_iff,e₁,e₂,
    and_iff_right (div_pos hu hc),and_iff_right (div_pos hv hc),
    ← sq_lt_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hc.le),
    div_pow,Real.sq_sqrt (mul_nonneg hu.le hv.le),div_mul_div_comm,pow_two c]

private theorem weighted_point (x y : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : 0 < r+s) :
    ∃ z : ℂ, ‖z - x‖ = r/(r+s)*‖x-y‖ ∧ ‖z - y‖ = s/(r+s)*‖x-y‖ := by
  let z := (r/(r+s)) • (y-x) + x
  have he : z - y = (s/(r+s)) • (x-y) := by
    have ha : r/(r+s) + s/(r+s) = 1 := by rw [← add_div,div_self h.ne']
    have hb := congrArg (fun t : ℝ ↦ t • (x-y)) ha
    rw [add_smul,one_smul] at hb
    unfold z
    rw [← neg_sub x y,smul_neg]
    calc
      _ = -(r/(r+s)) • (x-y) + (x-y) := by rw [neg_smul]; abel
      _ = _ := by rw [neg_smul,neg_add_eq_iff_eq_add]; exact hb.symm
  refine ⟨z,?_,?_⟩
  · unfold z
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr h.le),
      norm_sub_rev]
  · rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs h.le)]

private theorem centers_le (x y z : ℂ) : ‖x-y‖ ≤ ‖z-x‖ + ‖z-y‖ := by
  simpa only [dist_eq_norm, norm_sub_rev x z] using dist_triangle x z y

theorem disks_meet (x y : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ z : ℂ, ‖z - x‖ ≤ r ∧ ‖z - y‖ ≤ s) ↔ ‖x-y‖ ≤ r+s := by
  constructor
  · rintro ⟨z,h₁,h₂⟩
    exact (centers_le _ _ _).trans (add_le_add h₁ h₂)
  · intro h
    rcases (add_nonneg hr hs).eq_or_lt with hz | hz
    · exact ⟨x,by simpa using hr,by linarith⟩
    obtain ⟨z,h₁,h₂⟩ := weighted_point x y hr hs hz
    refine ⟨z,?_,?_⟩
    · rw [h₁]
      exact (mul_le_mul_of_nonneg_left h (div_nonneg hr hz.le)).trans_eq
        (div_mul_cancel₀ _ hz.ne')
    · rw [h₂]
      exact (mul_le_mul_of_nonneg_left h (div_nonneg hs hz.le)).trans_eq
        (div_mul_cancel₀ _ hz.ne')

theorem open_disks_meet (x y : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∃ z : ℂ, ‖z - x‖ < r ∧ ‖z - y‖ < s) ↔ ‖x-y‖ < r+s := by
  constructor
  · rintro ⟨z,h₁,h₂⟩
    exact (centers_le _ _ _).trans_lt (add_lt_add h₁ h₂)
  · intro h
    have hz := add_pos hr hs
    obtain ⟨z,h₁,h₂⟩ := weighted_point x y hr.le hs.le hz
    refine ⟨z,?_,?_⟩
    · rw [h₁]
      exact (mul_lt_mul_of_pos_left h (div_pos hr hz)).trans_eq (div_mul_cancel₀ _ hz.ne')
    · rw [h₂]
      exact (mul_lt_mul_of_pos_left h (div_pos hs hz)).trans_eq (div_mul_cancel₀ _ hz.ne')

end
end CutDisks
