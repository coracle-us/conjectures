/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Delay

/-!
# The first width at which all primes have stabilized
-/
open Finset AlonTarsiConstants
open scoped Nat
namespace Rect

lemma two_largest (p s : ℕ) [hp : Fact p.Prime] :
    reach p s ≤ s + padicValNat 2 (s !) := by
  unfold reach offset
  apply Nat.add_le_add_left
  refine le_trans (fac_mono p (Nat.div_le_self s (p-1))) ?_
  rw [padicValNat_factorial_sum (Nat.lt_succ_self s),padicValNat_factorial_sum (Nat.lt_succ_self s)]
  exact sum_le_sum fun i _ => Nat.div_le_div_left
    (Nat.pow_le_pow_left hp.out.two_le i) (by positivity)

theorem first_stable (s m : ℕ) (hm : 0 < m) :
    (∀ p : ℕ, p.Prime → ∀ M : Table m, (p : ℤ)^stable p (s+1) ∣ signed (s+1) M) ↔
      s + padicValNat 2 (s !) ≤ m := by
  constructor
  · intro H
    have h := necessary hm (H 2 Nat.prime_two)
    simpa [onset] using h
  · intro h p hp M
    let _ : Fact p.Prime := ⟨hp⟩
    exact at_reach ((two_largest p s).trans h) M

end Rect
