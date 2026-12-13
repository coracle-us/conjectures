/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Cost
import Rect.Content

/-!
# Accounting through degree 2p(p−1)

Only the first two levels of Legendre's formula can contribute. Define
hit t x to be one when x has reached t, and zero otherwise.
-/

open Finset AlonTarsiConstants
open scoped Nat

namespace Rect

def hit (t x : ℕ) : ℕ := if t ≤ x then 1 else 0

lemma hit_sum (t x a : ℕ) : ∑ j ∈ range a, hit t (x+j) = a - (t-x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih, hit]
    split <;> omega

lemma hit_div (p x : ℕ) (hx : x < 2*p^2) : x / p^2 = hit (p^2) x := by
  unfold hit
  split
  · apply Nat.div_eq_of_lt_le <;> simpa using ‹_›
  · exact Nat.div_eq_of_lt (by omega)

variable {p x r : ℕ} [hp : Fact p.Prime]

lemma two_le_cube (p : ℕ) [Fact p.Prime] : 2*p^2 ≤ p^3 := by
  rw [pow_succ p 2, mul_comm (p^2)]
  exact Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le

lemma fac_two (h : x < 2*p^2) :
    padicValNat p (x !) = x/p + hit (p^2) x := by
  have hl : Nat.log p x < 3 := by
    by_cases hx : x = 0
    · simp [hx]
    exact Nat.log_lt_of_lt_pow hx (h.trans_le (two_le_cube p))
  rw [padicValNat_factorial hl, sum_Ico_succ_top (by decide : 1 ≤ 2),
    sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add,
    pow_one, hit_div p x h]

lemma fac_small (h : x < p) : padicValNat p (x !) = 0 := by
  have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
  rw [fac_two (by omega), Nat.div_eq_of_lt h, hit]
  split <;> omega

lemma deg_bound (hr : r ≤ 2*p*(p-1)) : r + 2*p ≤ 2*p^2 := by
  have hp0 := hp.out.pos
  rw [Nat.mul_sub_one] at hr
  rw [pow_two, ← mul_assoc]
  have := Nat.le_mul_of_pos_right (2*p) hp0
  omega

lemma mu_two (hr : r ≤ 2*p*(p-1)) (j : ℕ) :
    factorialMin p r (j+1) = q p r (j+1) + if j = 0 then hit (p^2) r else 0 := by
  have hp0 := hp.out.pos
  have hp1 := hp.out.one_lt
  have hr' : r < 2*p^2 := by have := deg_bound hr; omega
  rw [factorialMin_eq (by omega), factorialMinFormula_eq_sum hp1 (by omega)
    (show r < r+3 by omega)]
  have h3 : ∑ h ∈ Ico 1 3, fmTerm p r (j+1) h =
      ∑ h ∈ Ico 1 (r+3), fmTerm p r (j+1) h := by
    refine sum_subset (Ico_subset_Ico_right (by omega)) ?_
    intro h hh hn
    have hh' : 3 ≤ h := by simp only [mem_Ico] at hh hn; omega
    apply fmTerm_eq_zero hp1 (by omega)
    exact lt_of_lt_of_le (hr'.trans_le (two_le_cube _)) (Nat.pow_le_pow_right hp0 hh')
  rw [← h3, sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1),
    Ico_self, sum_empty, zero_add]
  simp only [fmTerm, q, pow_one, show r + (j+1) - 1 = r+j by omega, Nat.add_sub_cancel]
  by_cases hj : j = 0
  · simp [hj, hit_div p _ hr']
  · have h : (r+j) / p^2 < j+1 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h1 := deg_bound hr
      have H := Nat.le_mul_of_pos_right (j-1) (show 0 < p^2 by positivity)
      have hx : (j+1) * p^2 = (j-1) * p^2 + 2*p^2 := by
        rw [← add_mul]; congr 1; omega
      omega
    simp [hj, Nat.sub_eq_zero_of_le (show (r+j)/p^2 ≤ j by omega)]

lemma transport_two (hr : r ≤ 2*p*(p-1)) (m : ℕ) (hm : 0 < m) :
    transportExp p r m = (∑ j ∈ range m, q p r (j+1)) + hit (p^2) r := by
  unfold transportExp
  simp_rw [mu_two hr]
  rw [sum_add_distrib]
  simp [hm]

end Rect
