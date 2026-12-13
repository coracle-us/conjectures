/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Rows
import Rect.Cost

open Finset AlonTarsiConstants
open scoped Nat

namespace Rect

variable {p r k : ℕ}

/-- The factorial bound, written in the present notation. -/
theorem plain (h : extra p r k = 0) (N : Table k) : (p : ℤ) ^ target p r k ∣ signed r N := by
  simpa only [target, h, add_zero, signed, mfact, Nat.cast_prod] using divided_detX_pow p r k N

lemma dvd_rising (p r k : ℕ) :
    (p : ℤ) ^ risingVal p r k ∣ ∏ j ∈ range k, ((r + j : ℕ) : ℤ) := by
  rw [risingVal, ← prod_pow_eq_pow_sum, ← Nat.cast_prod]
  norm_cast
  exact prod_dvd_prod_of_dvd _ _ (fun _ _ => pow_padicValNat_dvd)

/-- A two-dimensional recurrence. At the boundary contract a row containing a
zero. In the interior use the coefficient identity triangularly. -/
theorem step {a b e : ℕ}
    (width : ∀ N : Table k, (p : ℤ) ^ a ∣ signed (r + 1) N)
    (degree : ∀ N : Table (k + 1), (p : ℤ) ^ b ∣ signed r N)
    (h₁ : e ≤ factorialMin p (r + 1) k + a)
    (h₂ : e ≤ risingVal p (r + 1) (k + 1) + b)
    (N : Table (k + 1)) : (p : ℤ) ^ e ∣ signed (r + 1) N := by
  refine extend_from_boundary (by omega) ?_ ?_ N
  · rintro d ⟨i,hi⟩
    refine (pow_dvd_pow (p : ℤ) h₁).trans ?_
    rw [pow_add]
    exact zero_entry width p d i i hi
  · intro d
    refine (pow_dvd_pow (p : ℤ) h₂).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (dvd_rising _ _ _) (degree d)

/-- Uniform strengthening of the transport bound, at every prime, degree and
width. The theorem does not require balanced margins. -/
theorem lower (p : ℕ) [Fact p.Prime] (r k : ℕ) (N : Table k) :
    (p : ℤ) ^ target p r k ∣ signed r N := by
  induction r generalizing k with
  | zero => exact plain (by simp [extra, cap]) N
  | succ r deg =>
    induction k with
    | zero => exact plain (by
        unfold extra q cap
        have hp0 := (Fact.out : p.Prime).pos
        by_cases h : r + 1 ≤ p * (p - 1)
        · simp [Nat.sub_eq_zero_of_le h]
        · have : p - 1 ≤ r / p := by
            rw [Nat.le_div_iff_mul_le hp0, mul_comm]
            omega
          simp only [add_zero, Nat.add_sub_cancel, Nat.zero_sub, tsub_zero]
          omega) N
    | succ k wid =>
      by_cases hk : k = 0
      · subst k
        exact plain (extra_one p _) N
      rcases le_or_gt (extra p (r + 1) (k + 1)) (extra p (r + 1) k) with h | h
      · refine (pow_dvd_pow (p : ℤ) (target_width h)).trans ?_
        rw [pow_add]
        exact contract wid p N
      · exact step wid (deg _) (target_boundary (by omega) h) (target_deriv (by omega) h) N

end Rect
