/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.StableBound

/-!
# A common threshold and the specialization at two
-/

open Finset
open scoped Nat
noncomputable section
namespace Rect

variable {p : ℕ} [hp : Fact p.Prime]

lemma rising_factorial (p r k : ℕ) [Fact p.Prime] :
    padicValNat p (r !) + risingVal p (r+1) k = padicValNat p (r+k)! := by
  induction k with
  | zero => simp [risingVal]
  | succ k ih =>
    rw [show risingVal p (r+1) (k+1) =
        risingVal p (r+1) k + padicValNat p (r+1+k) from sum_range_succ _ _,
      ←add_assoc,ih,show r+1+k = r+k+1 by omega,show r+k.succ = r+k+1 by omega,
      Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_ne_zero _),add_comm]

lemma stable_increment (p r : ℕ) [Fact p.Prime] :
    padicValNat p (r !) + risingVal p (r+1) (r/(p-1)) =
    padicValNat p (r/(p-1))! + r/(p-1) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  let a := r/(p-1)
  have he : r+a = r%(p-1)+p*a := by
    have h : r%(p-1)+a*(p-1) = r := by rw [mul_comm]; exact Nat.mod_add_div _ _
    rw [←add_back,←add_assoc,h]
  rw [rising_factorial, he, digit_free _ (lt_trans (Nat.mod_lt r (by omega))
    (by omega)),padicValNat_factorial_mul]

theorem stable_le (p r : ℕ) [Fact p.Prime] : stable p r ≤ r.choose 2 := by
  induction r with
  | zero => simp [stable]
  | succ r ih =>
    have h := stable_increment p r
    have ha := Nat.div_le_self r (p-1)
    have hf : padicValNat p (r/(p-1))! ≤ padicValNat p (r !) :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero r)).mp
        (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial ha))
    rw [stable_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    change stable p r + _ ≤ r + r.choose 2
    omega

theorem stable_two (r : ℕ) : stable 2 r = r.choose 2 := by
  induction r with
  | zero => simp [stable]
  | succ r ih =>
    have h := stable_increment 2 r
    rw [stable_succ,Nat.choose_succ_succ,Nat.choose_one_right,ih]
    change r.choose 2 + _ = r + r.choose 2
    rw [show 2-1 = (1:ℕ) by decide, Nat.div_one] at h ⊢
    omega

lemma binom_le_square (r : ℕ) : r.choose 2 ≤ (r-1)^2 := by
  rw [Nat.choose_two_right]
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.add_sub_cancel,pow_two,Nat.succ_mul]
    have : r ≤ r*r := by nlinarith
    omega

theorem stable_wide (p r : ℕ) [Fact p.Prime] {m : ℕ} (hm : (r-1)^2 < m) (M : Table m) :
    (p : ℤ)^stable p r ∣ signed r M := by
  have h := (stable_le p r).trans (binom_le_square r)
  have H := stable_lower p r (by omega : 0 < m) M
  rwa [progress,min_eq_left (by omega)] at H

end Rect
end
