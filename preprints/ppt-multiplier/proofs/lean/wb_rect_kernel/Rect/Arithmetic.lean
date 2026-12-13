import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the rank obstruction

Keep the quadratic criterion over the naturals without truncated
subtraction. The ceiling formula is derived using the Galois connection
for natural ceiling division.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Rect

def threshold (a b : ℕ) : ℕ := (a^2 + b^2 - (a.gcd b)^2) ⌈/⌉ (a*b)

def Admissible (a b r : ℕ) : Prop := a^2 + b^2 ≤ r*a*b + (a.gcd b)^2

variable {a b c r : ℕ}

theorem threshold_le (ha : 0 < a) (hb : 0 < b) :
    threshold a b ≤ r ↔ Admissible a b r := by
  rw [threshold,ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb),Nat.sub_le_iff_le_add,
      mul_comm (a*b) r,←mul_assoc]
  rfl

theorem admissible_symm : Admissible a b r ↔ Admissible b a r := by
  unfold Admissible
  rw [add_comm (a^2),Nat.gcd_comm a b,mul_right_comm r a b]

theorem Admissible.width (h : Admissible a b r) (ha : 0 < a) (hb : 0 < b) :
    b ≤ r*a := by
  have hg := Nat.gcd_le_left b ha
  apply Nat.le_of_mul_le_mul_right _ hb
  unfold Admissible at h
  nlinarith

theorem admissible_bulk (hab : a ≤ b) (h : a+b ≤ r*a) : Admissible a b r := by
  unfold Admissible
  nlinarith [Nat.mul_le_mul_right a hab,Nat.mul_le_mul_right b h]

theorem admissible_edge (h : b = r*a) : Admissible a b r := by
  unfold Admissible
  rw [Nat.gcd_eq_left (show a ∣ b by rw [h]; exact dvd_mul_left _ _),←h,pow_two b,add_comm]

theorem gcd_shift (h : b+c = r*a) : a.gcd b = a.gcd c := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have ht : a.gcd b ∣ r*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    rw [←show r*a-b=c by omega]
    exact Nat.dvd_sub ht (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have ht : a.gcd c ∣ r*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    rw [←show r*a-c=b by omega]
    exact Nat.dvd_sub ht (Nat.gcd_dvd_right _ _)

theorem admissible_shift (h : b+c = r*a) :
    Admissible a b r ↔ Admissible a c r := by
  have he : b^2 + r*a*c = c^2 + r*a*b := by rw [←h]; ring
  unfold Admissible
  rw [gcd_shift h]
  omega

theorem threshold_three_five : threshold 3 5 = 3 := by decide

theorem width_three_five : (5:ℕ) ⌈/⌉ 3 = 2 := by decide

end Rect
