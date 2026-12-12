import ThresholdScalar

/-! # Strict optimality of adjacent pairs and the uniform constant -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

def cost (u v b : ℝ) := top (3*u - 2*b) (u+10*b/3) (v-2*b)

def first (u v : ℝ) := 2*u + Real.sqrt (u^2+4*v^2/3)

theorem cost_zero (u v : ℝ) : cost u v 0 = first u v := by
  unfold cost top rad first
  ring_nf

variable {u v b : ℝ}

theorem first_id (u v : ℝ) :
    (first u v-2*u)^2 = u^2+4*v^2/3 := by
  unfold first
  rw [add_sub_cancel_left,Real.sq_sqrt (by positivity)]

theorem first_strict (hu : 0 < u) (hv : 2*u ≤ v) :
    13*u/3 < first u v ∧ first u v < 4*v - 3*u := by
  have h := first_id u v
  have h0 : 0 ≤ first u v-2*u := by
    unfold first
    rw [add_sub_cancel_left]
    positivity
  have eu := sq_pos_of_pos hu
  have ev := sub_nonneg.mpr hv
  have ep := mul_nonneg hu.le ev
  have evv := sq_nonneg (v-2*u)
  constructor
  · by_contra! ha
    have he := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 13*u/3 + first u v - 4*u by linarith)
    nlinarith only [h,he,eu,ep,evv]
  · by_contra! ha
    have he := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ first u v + (4*v-3*u)-4*u by linarith)
    nlinarith only [h,he,eu,ep,evv]

theorem cost_lt (hb : 0 < b) (hbu : b ≤ u) (hv : 2*u ≤ v) :
    cost u v b < first u v := by
  obtain ⟨hl,hr⟩ := first_strict (hb.trans_le hbu) hv
  apply lt_of_strict (by linarith : u+10*b/3 < first u v)
  have he := mul_pos hb (show 0 < 4*v-3*u-first u v by linarith)
  nlinarith only [he,first_id u v,mul_nonneg hb.le (sub_nonneg.mpr hbu)]

def worst : ℝ := (6+Real.sqrt 57)/21

theorem worst_bounds : 5/8 < worst ∧ worst < 2/3 := by
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 57 by norm_num)
  have hu := Real.sqrt_nonneg 57
  unfold worst
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 57 - 7)]
  · nlinarith

theorem first_eq (u : ℝ) (hu : 0 ≤ u) :
    first u (2*u) = (3*u+2*(2*u))*worst := by
  have he : Real.sqrt (u^2 + 4*(2*u)^2/3) = u * Real.sqrt 57 / 3 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 57 by norm_num)
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    linear_combination -(u^2/9)*h
  rw [first,he,worst]
  ring

theorem first_lt (hu : 0 ≤ u) (hv : 2*u < v) :
    first u v < (3*u+2*v)*worst := by
  have ha : 4*(7*worst-2)*worst - 16/3 > 0 := by
    have hw := worst_bounds.1
    nlinarith [sq_nonneg (worst-5/8)]
  have hd : 4*worst^2-4/3 > 0 := by nlinarith [worst_bounds.1]
  have hz := first_id u (2*u)
  rw [first_eq u hu] at hz
  have hs : (first u v-2*u)^2 < ((3*u+2*v)*worst-2*u)^2 := by
    rw [first_id]
    nlinarith only [hz, mul_pos (sq_pos_of_pos (sub_pos.mpr hv)) hd,
      mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv.le)) ha.le]
  have hb : 0 ≤ (3*u+2*v)*worst-2*u := by
    nlinarith [mul_nonneg (show 0 ≤ 3*u+2*v by linarith) (sub_nonneg.mpr worst_bounds.1.le)]
  by_contra! he
  exact hs.not_ge (pow_le_pow_left₀ hb (sub_le_sub_right he (2*u)) 2)

end Bell.Threshold
