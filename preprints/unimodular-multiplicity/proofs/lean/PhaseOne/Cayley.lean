import PhaseOne.Alternate

/-! # Exact rational phase adjustments -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def tangent (z w : ℂ) : ℂ := (conj z*w - z*conj w)/2

def turn (z w : ℂ) : ℂ := z*((1+tangent z w)/(1-tangent z w))

def err (z w : ℂ) : ℂ := turn z w - z - (w-z^2*conj w)

variable {z : ℂ}

lemma bar_tangent (z w : ℂ) : conj (tangent z w) = -tangent z w := by
  simp [tangent, show conj (2:ℂ) = 2 by rw [map_ofNat]]; ring

lemma tangent_neg (hz : ‖z‖ = 1) (w : ℂ) : 2*z*tangent z w = w-z^2*conj w := by
  have h : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  unfold tangent
  linear_combination w * h

lemma tangent_norm (hz : ‖z‖ = 1) (w : ℂ) : ‖tangent z w‖ ≤ ‖w‖ := by
  rw [tangent,norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (conj z*w) (z*conj w)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,hz] at h
  linarith

lemma tangent_sub (z w v : ℂ) : tangent z w - tangent z v = tangent z (w-v) := by
  simp [tangent]; ring

lemma den_norm (z w : ℂ) : ‖1+tangent z w‖ = ‖1-tangent z w‖ := by
  rw [← Complex.norm_conj (1+tangent z w),map_add,map_one,bar_tangent,sub_eq_add_neg]

lemma den_bound (z w : ℂ) : 1 ≤ ‖1-tangent z w‖ := by
  have h := norm_add_le (1+tangent z w) (1-tangent z w)
  rw [show 1+tangent z w+(1-tangent z w) = 2 by ring,Complex.norm_ofNat,den_norm] at h
  linarith

lemma den_ne (z w : ℂ) : 1-tangent z w ≠ 0 := by
  intro h
  have ht := den_bound z w
  rw [h,norm_zero] at ht
  linarith

lemma turn_unit (hz : ‖z‖ = 1) (w : ℂ) : ‖turn z w‖ = 1 := by
  rw [turn,norm_mul,hz,one_mul,norm_div,den_norm,div_self (norm_ne_zero_iff.mpr (den_ne _ _))]

lemma turn_close (hz : ‖z‖ = 1) (w : ℂ) : ‖turn z w - z‖ ≤ 2*‖w‖ := by
  have h : turn z w-z = 2*z*tangent z w/(1-tangent z w) := by
    rw [turn]; field_simp [den_ne]; ring
  rw [h,norm_div,norm_mul,norm_mul,hz,Complex.norm_ofNat,mul_one]
  exact (div_le_self (by positivity) (den_bound _ _)).trans
    (mul_le_mul_of_nonneg_left (tangent_norm hz _) (by norm_num))

lemma err_bound (hz : ‖z‖ = 1) (w : ℂ) : ‖err z w‖ ≤ 2*‖w‖*‖w‖ := by
  have h : err z w = 2*z*tangent z w*tangent z w/(1-tangent z w) := by
    rw [err,← tangent_neg hz,turn]; field_simp [den_ne]; ring
  rw [h,norm_div,norm_mul,norm_mul,norm_mul,hz,Complex.norm_ofNat,mul_one]
  refine (div_le_self (by positivity) (den_bound _ _)).trans ?_
  gcongr <;> exact tangent_norm hz w

private lemma two_den {a b : ℂ} (ha : 1 ≤ ‖1-a‖) (hb : 1 ≤ ‖1-b‖) :
    ‖1 / ((1-a)*(1-b)) - 1‖ ≤ ‖a‖+‖b‖ := by
  have h1 : 1-a ≠ 0 := norm_pos_iff.mp (by linarith)
  have h2 : 1-b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show 1/((1-a)*(1-b))-1 = a/(1-a) + b/((1-a)*(1-b)) by field_simp; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]; exact div_le_self (norm_nonneg _) ha
  · rw [norm_div,norm_mul]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)

lemma err_lip (hz : ‖z‖ = 1) (w v : ℂ) :
    ‖err z w-err z v‖ ≤ 2*‖w-v‖*(‖w‖+‖v‖) := by
  have h : err z w-err z v = 2*z*(tangent z w-tangent z v) *
      (1/((1-tangent z w)*(1-tangent z v))-1) := by
    rw [err,err,← tangent_neg hz,← tangent_neg hz,turn,turn]
    field_simp [den_ne]; ring
  rw [h,tangent_sub,norm_mul,norm_mul,norm_mul,hz,Complex.norm_ofNat,mul_one]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · gcongr; exact tangent_norm hz _
  exact (two_den (den_bound _ _) (den_bound _ _)).trans
    (add_le_add (tangent_norm hz _) (tangent_norm hz _))

end PhaseOne
