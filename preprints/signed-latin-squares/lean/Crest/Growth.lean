import Crest.Weighted
/-! The gain from shorter cycles after charging the factorial part of the stabilizer. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p a x b : ℕ}

lemma rise_bound (hp : 2 ≤ p) (x : ℕ) : x ≤ rise p x*(p-1) ∧
    rise p x*(p-1) < x+(p-1) := by
  rw [rise]
  split
  · subst x
    simp only [zero_mul,zero_add]
    omega
  rw [Nat.succ_mul]
  have h := Nat.div_mul_le_self (x-1) (p-1)
  have h' : x-1 < (x-1)/(p-1)*(p-1)+(p-1) := Nat.lt_div_mul_add (by omega)
  omega

lemma rise_sub (hp : 2 ≤ p) (x a : ℕ) :
    rise p (x+a) ≤ rise p x + rise p a := by
  rw [rise]
  split
  · omega
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul (by omega),add_mul]
  have h := (rise_bound hp x).1
  have h' := (rise_bound hp a).1
  omega

lemma rise_half (hp5 : 5 ≤ p) (ha : 2 ≤ a) :
    2*rise p a ≤ a := by
  have h : (a-1)/(p-1) ≤ (a-1)/4 := Nat.div_le_div_left (by omega) (by decide)
  rw [rise]
  split <;> omega

lemma step_up (hp5 : 5 ≤ p) (ha : 2 ≤ a) (x : ℕ) :
    2 * surplus p a x + a ≤ 2 * surplus p a (x+1) := by
  have h1 : surplus p (a+1) x = surplus p a x + (x+a-rise p (x+a)) := by
    rw [surplus,sum_range_succ]; rfl
  have h2 : surplus p (a+1) x = surplus p a (x+1) + (x-rise p x) := by
    rw [surplus,sum_range_succ',surplus]
    simp only [add_zero,← Nat.add_assoc,Nat.add_right_comm]
  have h3 := rise_sub (show 2 ≤ p by omega) x a
  have h4 := rise_half hp5 ha
  have h5 := rise_le p x
  omega

lemma long_gain (hp5 : 5 ≤ p) (ha : 2 ≤ a) (x : ℕ) :
    2 * surplus p a 0 + a*x ≤ 2 * surplus p a x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.mul_succ]
    have := step_up hp5 ha x
    omega

variable [hp : Fact p.Prime]

lemma net_gain (hp5 : 5 ≤ p) (ha : 2 ≤ a) (hb : b ≤ a) (x : ℕ) :
    5 * surplus p a 0 + 5*b*fac p x + 2*x ≤ 5 * surplus p a x := by
  have h1 := long_gain hp5 ha x
  have h2 := Nat.mul_le_mul_left a (fact_le hp5 x)
  have h3 := Nat.mul_le_mul_right (fac p x) hb
  have h4 := Nat.mul_le_mul_right x ha
  nlinarith only [h1,h2,h3,h4,Nat.zero_le x]

end Crest
