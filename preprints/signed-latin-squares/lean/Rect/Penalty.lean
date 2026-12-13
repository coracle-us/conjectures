/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Slope

/-!
# A sum of truncated linear functions as a bound on the remaining deficit
-/

open Finset AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {p s m j k : ℕ} [hp : Fact p.Prime]

def penalty (p r m : ℕ) := ∑ i ∈ range r, (reach p i - m)

lemma penalty_succ (p s m : ℕ) :
    penalty p (s+1) m = penalty p s m + (reach p s - m) := sum_range_succ _ _

lemma penalty_end (h : reach p s ≤ m) : penalty p (s+1) m = 0 := by
  apply sum_eq_zero
  intro i hi
  exact Nat.sub_eq_zero_of_le ((reach_mono p (Nat.le_of_lt_succ (mem_range.mp hi))).trans h)

lemma penalty_start (p s : ℕ) [Fact p.Prime] : stable p s ≤ penalty p s 0 := by
  unfold stable penalty
  exact sum_le_sum fun i _ => by rw [tsub_zero]; exact zero_cost p i

lemma penalty_shift (p m s : ℕ) [Fact p.Prime] :
    penalty p s m ≤ penalty p (s+1) (m+1) := by
  unfold penalty
  rw [sum_range_succ',reach_zero,Nat.zero_sub,add_zero]
  exact sum_le_sum fun i _ => by
    have := offset_mono p (show i ≤ i+1 by omega)
    unfold reach
    omega

/-- Width branch. At most s-j summands can still change. -/
lemma penalty_width (h : j ≤ s) (hj : reach p j ≤ m) :
    penalty p (s+1) m ≤ penalty p (s+1) (m+1) + (s-j) := by
  induction s,h using Nat.le_induction with
  | base => rw [penalty_end hj]; omega
  | succ s hs ih =>
    rw [penalty_succ p (s+1),penalty_succ p (s+1)]
    omega

/-- Degree branch. The terms beyond j are untruncated, and their excess
over the previous degree telescopes. -/
lemma penalty_degree (h : j ≤ s) (hj : m ≤ reach p j) :
    penalty p s m + offset p s ≤ penalty p (s+1) (m+1) + offset p j := by
  induction s,h using Nat.le_induction with
  | base => exact Nat.add_le_add_right (penalty_shift p m j) _
  | succ s hs ih =>
    have h₁ := hj.trans (reach_mono p hs)
    have h₂ := offset_mono p (Nat.le_succ s)
    rw [penalty_succ p s,penalty_succ p (s+1)]
    unfold reach at h₁ ⊢
    omega

def guarantee (p r m : ℕ) := stable p r - penalty p r m

lemma guarantee_interior (p s m : ℕ) [Fact p.Prime] :
    guarantee p (s+1) m ≤ risingVal p (s+1) m + guarantee p s m := by
  have := full_cost p s m
  unfold guarantee
  rw [stable_succ,penalty_succ]
  omega

lemma guarantee_corner (p s m : ℕ) [Fact p.Prime] (hk : 0 < k) :
    guarantee p (s+1) (m+1) ≤ factorialMin p (s+1) k +
      max (guarantee p (s+1) m) (guarantee p s m + risingVal p (s+1) k) := by
  let j := s - factorialMin p (s+1) k
  rcases le_total (reach p j) m with hj | hj
  · have hh := penalty_width (Nat.sub_le _ _) hj
    unfold guarantee
    omega
  · have hh := penalty_degree (Nat.sub_le _ _) hj
    have hc := short_cost (p := p) s hk
    unfold guarantee
    rw [stable_succ]
    omega

theorem linear_lower (p r m : ℕ) [Fact p.Prime] (M : Table m) :
    (p : ℤ)^guarantee p r m ∣ signed r M := by
  induction r generalizing m with
  | zero => simp [guarantee,stable]
  | succ r deg =>
    induction m with
    | zero => simp [guarantee,Nat.sub_eq_zero_of_le (penalty_start p (r+1))]
    | succ m wid =>
      exact permanent_step wid (deg m) (deg (m+1))
        (fun _ hk _ => guarantee_corner p r m hk) (guarantee_interior _ _ _) M

theorem at_reach (h : reach p s ≤ m) (M : Table m) :
    (p : ℤ)^stable p (s+1) ∣ signed (s+1) M := by
  have H := linear_lower p (s+1) m M
  rwa [guarantee,penalty_end h,tsub_zero] at H

end Rect
end
