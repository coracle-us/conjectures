import Crest.Growth
/-! The one-level cases of the growing excess, including the first positive digit. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p a x n : ℕ} [hp : Fact p.Prime]

lemma zero_small (ha : a < p) : fac p a=0 := by
  apply padicValNat.eq_zero_of_not_dvd
  have hc := hp.out.coprime_factorial_of_lt ha
  intro hd
  have he := hc.gcd_eq_one
  rw [Nat.gcd_eq_left hd] at he
  exact hp.out.ne_one he

omit hp in
lemma six_zero (hp5 : 5 ≤ p) : 9 ≤ surplus p 6 0 := by
  have h := linear_rise hp5 5
  rw [show 6=5+1 by decide,surplus,sum_range_succ,← surplus,five_zero hp5,zero_add]
  omega

lemma one_base (hp5 : 5 ≤ p) (ha : 2 ≤ a) :
    3*a+fac p a ≤ surplus p a 0 + 10 := by
  have h := fact_lt hp5 (show 0 < a by omega)
  have h0 := quad_zero hp5 (show 0 < a by omega)
  by_cases h8 : 8 ≤ a
  · have h1 : 35*a ≤ 3*a*a+88 := by nlinarith
    omega
  interval_cases a
  · omega
  · omega
  · omega
  · rw [five_zero hp5]; omega
  · have := six_zero hp5
    omega
  · omega

lemma one_long (hp5 : 5 ≤ p) (ha : 0 < a) (x : ℕ) :
    5 * (load p 0 a x + 2*a) + 2*x ≤ 5 * (surplus p a x + 10) := by
  rw [load,zero_add,one_mul]
  by_cases he : a=1
  · subst a
    have h := quad hp5 1 x
    have hf := fact_le hp5 x
    rw [zero_small (show 1 < p by omega)]
    omega
  have h := one_base hp5 (show 2 ≤ a by omega)
  have h1 := net_gain hp5 (show 2 ≤ a by omega) (show 1 ≤ a by omega) x
  omega

lemma one_first (hp5 : 5 ≤ p) (ha : 0 < a)
    (hn : 4*p < x+p*a) (h5 : p ≠ 5 ∨ x+p*a ≠ 25) :
    load p 0 a x + 1 ≤ surplus p a x := by
  have h := one_long hp5 ha x
  by_cases h6 : 6 ≤ a
  · omega
  rw [load,zero_add,one_mul] at *
  have h0 := quad hp5 a x
  have hf := fact_le hp5 x
  have ha' := fact_lt hp5 ha
  by_cases hX : x=0
  · subst x
    have ha5 : a=5 := by
      by_contra hb
      have he := Nat.mul_le_mul_left p (show a ≤ 4 by omega)
      rw [mul_comm p 4] at he
      omega
    subst a
    rw [five_zero hp5,fac_zero,zero_small (show 5 < p by omega)]
  have h1 := fact_lt hp5 (show 0 < x by omega)
  interval_cases a <;> omega

end Crest
