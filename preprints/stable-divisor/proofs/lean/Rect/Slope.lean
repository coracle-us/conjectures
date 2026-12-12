/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Ceiling

/-!
# The cost of a short alternating sum

Let s be the old degree and k the alternating size. If μ is the minimum
factorial cost for distributing s+1 objects in k boxes, then the unspent
part of the stable increment is bounded by the change in the factorial
valuation of floor(s/(p−1)) over the most recent μ steps.
-/

open Finset AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {p s m k : ℕ} [hp : Fact p.Prime]

lemma fac_mono (p : ℕ) [Fact p.Prime] {i j : ℕ} (h : i ≤ j) :
    padicValNat p (i !) ≤ padicValNat p (j !) :=
  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp
    (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial h))

lemma fac_div (p j : ℕ) [Fact p.Prime] :
    padicValNat p (j !) = padicValNat p (j/p)! + j/p := by
  rw [← padicValNat_factorial_mul,padicValNat_mul_div_factorial]

def offset (p i : ℕ) := padicValNat p (i/(p-1))!
def reach (p i : ℕ) := i + offset p i

lemma offset_mono (p : ℕ) [Fact p.Prime] : Monotone (offset p) :=
  fun _ _ h => fac_mono _ (Nat.div_le_div_right h)

lemma reach_mono (p : ℕ) [Fact p.Prime] : Monotone (reach p) :=
  fun _ _ h => Nat.add_le_add h (offset_mono p h)

@[simp] lemma offset_zero (p : ℕ) : offset p 0 = 0 := by simp [offset]
@[simp] lemma reach_zero (p : ℕ) : reach p 0 = 0 := by simp [reach]

lemma zero_cost (p s : ℕ) [Fact p.Prime] :
    risingVal p (s+1) (s/(p-1)) ≤ reach p s := by
  have H := stable_increment p s
  have := Nat.div_le_self s (p-1)
  unfold reach offset
  omega

lemma full_cost (p s k : ℕ) [Fact p.Prime] :
    risingVal p (s+1) (s/(p-1)) ≤ risingVal p (s+1) k + (reach p s - k) := by
  rcases le_total (s/(p-1)) k with h|h
  · exact (more_rising p _ h).trans (Nat.le_add_right _ _)
  have h₁ := stable_increment p s
  have h₂ := rising_factorial p s k
  have h₃ := Nat.div_le_self s (p-1)
  have hp1 := (Fact.out : p.Prime).one_lt
  have hk := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp h
  have hh : k ≤ (s+k)/p := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm,←add_back]
    omega
  have h₄ := fac_div p (s+k)
  unfold reach offset
  omega

lemma short_floor (s : ℕ) (hk : 0 < k) :
    (s - factorialMin p (s+1) k)/(p-1) ≤ (s+k)/p ∧
    s/(p-1) ≤ (s+k)/p + factorialMin p (s+1) k := by
  have hp1 := hp.out.one_lt
  let d := (s+k)/p
  let μ := factorialMin p (s+1) k
  have hμ : d - (k-1) ≤ μ := by
    unfold μ
    rw [factorialMin_eq hk, factorialMinFormula]
    have h := single_le_sum (f := fmTerm p (s+1) k) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr (by omega : 1 ≤ 1 ∧ 1 < s+1+1))
    rwa [fmTerm,pow_one,show s+1+k-1=s+k by omega] at h
  have hs : s+k < p * (d+1) := Nat.lt_mul_div_succ _ hp.out.pos
  rw [Nat.mul_succ,←add_back] at hs
  have h₁ : s < (d+1)*(p-1) + μ := by rw [Nat.succ_mul]; omega
  have h₂ : μ ≤ μ*(p-1) := Nat.le_mul_of_pos_right μ (by omega)
  have h₃ : 0 < (d+1)*(p-1) := Nat.mul_pos (Nat.succ_pos d) (by omega)
  constructor
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact (show s-μ < (d+1)*(p-1) by omega)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    change s < (d+μ+1)*(p-1)
    rw [add_right_comm,add_mul]
    omega

lemma short_cost (s : ℕ) (hk : 0 < k) :
    risingVal p (s+1) (s/(p-1)) + offset p (s - factorialMin p (s+1) k) ≤
      risingVal p (s+1) k + factorialMin p (s+1) k + offset p s := by
  obtain ⟨h₁,h₂⟩ := short_floor (p := p) s hk
  have hf := fac_mono p h₁
  have h₃ := stable_increment p s
  have h₄ := rising_factorial p s k
  have h₅ := fac_div p (s+k)
  unfold offset
  omega

end Rect
end
