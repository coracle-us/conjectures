import BellBalance
import Mathlib.Analysis.Real.Sqrt

/-! # Two-sector optimal balancing and its matching test -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

def rad (a d c : ℝ) := ((a-d)/2)^2 + 4*c^2/3

def top (a d c : ℝ) := (a+d)/2 + Real.sqrt (rad a d c)

variable {a d c l : ℝ}

theorem rad_nonneg (a d c : ℝ) : 0 ≤ rad a d c := by
  unfold rad
  positivity

theorem bounds (a d c : ℝ) : a ≤ top a d c ∧ d ≤ top a d c := by
  have h : |(a-d)/2| ≤ Real.sqrt (rad a d c) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold rad
    exact le_add_of_nonneg_right (by positivity)
  unfold top
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem characteristic (a d c : ℝ) :
    (top a d c - a)*(top a d c - d) = 4*c^2/3 := by
  have h := Real.sq_sqrt (rad_nonneg a d c)
  unfold top
  unfold rad at *
  linear_combination h

theorem lt_of_strict (hd : d < l)
    (h : 4*c^2/3 < (l-a)*(l-d)) : top a d c < l := by
  by_contra! hb
  have hle := mul_le_mul (sub_le_sub_right hb a) (sub_le_sub_right hb d)
    (sub_nonneg.mpr hd.le) (sub_nonneg.mpr (bounds a d c).1)
  exact h.not_ge (hle.trans_eq (characteristic a d c))

theorem optimum (hc : 0 ≤ c) :
    (∃ z : ℝ, 0 < z ∧ a+2*c*z ≤ top a d c ∧ d+2*c/(3*z) ≤ top a d c) ∧
    (∃ x y : ℝ, 0 < x^2+3*y^2 ∧
       a*x^2 + 4*c*x*y + 3*d*y^2 = top a d c*(x^2+3*y^2)) := by
  obtain ⟨ha,hd⟩ := bounds a d c
  have he := characteristic a d c
  rcases hc.eq_or_lt with heq|hpos
  · subst c
    refine ⟨⟨1, by norm_num, by simpa using ha, by simpa using hd⟩,?_⟩
    rcases mul_eq_zero.mp (he.trans (by norm_num)) with h|h
    · exact ⟨1,0,by norm_num,by simp [sub_eq_zero.mp h]⟩
    · exact ⟨0,1,by norm_num,by simp [sub_eq_zero.mp h, mul_comm]⟩
  have ht : a < top a d c := by
    refine ha.lt_of_ne ?_
    intro h
    rw [← h,sub_self,zero_mul] at he
    exact (show 0 < 4*c^2/3 by positivity).ne he
  let z := (top a d c - a)/(2*c)
  have hz : 0 < z := div_pos (sub_pos.mpr ht) (by positivity)
  have h1 : a+2*c*z = top a d c := by
    unfold z
    field_simp
    ring
  have h2 : (top a d c-d)*(3*z) = 2*c := by
    unfold z
    field_simp
    linear_combination 3 * he
  refine ⟨⟨z,hz,h1.le,?_⟩,1,z,by positivity,?_⟩
  · have eq := (div_eq_iff (show 3*z ≠ 0 by positivity)).mpr h2.symm
    linarith
  · linear_combination h1 - z*h2

end Bell.Threshold
