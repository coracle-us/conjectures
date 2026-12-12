/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Chain

/-!
# Content products and prime valuations
-/

open Finset AlonTarsiConstants
open scoped Nat
namespace Rect

lemma total_succ (n : ℕ → ℕ) (l : ℕ) : totalTo n (l+1) = totalTo n l + n l :=
  sum_range_succ _ _

lemma block_factorial (k b s : ℕ) :
    blockCost k b s * ∏ j ∈ range k, (b+j)! = ∏ j ∈ range k, (b+s+j)! := by
  induction s with
  | zero => simp [blockCost]
  | succ s ih =>
    rw [show blockCost k b (s+1) = blockCost k b s * rising (b+s+1) k by
      rw [blockCost, blockCost, prod_range_succ], mul_right_comm, ih, rising, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [show b+s+1+j = (b+s+j)+1 by omega, show b+(s+1)+j = (b+s+j)+1 by omega,
      Nat.factorial_succ, mul_comm]

/-- Clearing denominators gives a product over the columns of the diagram. -/
theorem content_factorial (n : ℕ → ℕ) (l : ℕ) :
    content n l * ∏ j ∈ range l, (totalTo n (j+1) + j)! =
    ∏ j ∈ range l, (totalTo n (l+1) + j)! := by
  induction l with
  | zero => simp [content]
  | succ l ih =>
    rw [show content n (l+1) = content n l * blockCost (l+1) (totalTo n (l+1)) (n (l+1))
        by rw [content, content, prod_range_succ],
      prod_range_succ (fun j => (totalTo n (j+1) + j)!),
      total_succ n (l+1), ← block_factorial, prod_range_succ (fun j => (totalTo n (l+1) + j)!),
      ← ih]
    ac_rfl

def witness (m l : ℕ) (n : ℕ → ℕ) := content n l * fees m (l+1) n

lemma content_ne (n : ℕ → ℕ) (l : ℕ) : content n l ≠ 0 := by
  intro he
  have h := content_factorial n l
  rw [he, zero_mul] at h
  exact (prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _) h.symm

lemma fees_ne (m l : ℕ) (n : ℕ → ℕ) : fees m l n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Nat.factorial_ne_zero _)

lemma witness_ne (m l : ℕ) (n : ℕ → ℕ) : witness m l n ≠ 0 :=
  mul_ne_zero (content_ne _ _) (fees_ne _ _ _)

variable {p : ℕ} [Fact p.Prime]

lemma val_prod {ι : Type} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, padicValNat.mul (h i)
      (prod_ne_zero_iff.mpr fun j _ => h j), ih]

lemma val_content (p : ℕ) [Fact p.Prime] (n : ℕ → ℕ) (l : ℕ) :
    padicValNat p (content n l) + ∑ j ∈ range l, padicValNat p (totalTo n (j+1) + j)! =
    ∑ j ∈ range l, padicValNat p (totalTo n (l+1) + j)! := by
  rw [← val_prod _ _ (fun j => (totalTo n (j+1) + j)!) (fun _ => Nat.factorial_ne_zero _),
    ← val_prod _ _ (fun j => (totalTo n (l+1) + j)!) (fun _ => Nat.factorial_ne_zero _),
    ← padicValNat.mul (content_ne _ _) (prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _),
    content_factorial]

lemma val_fees (p : ℕ) [Fact p.Prime] (n : ℕ → ℕ) (m l : ℕ) :
    padicValNat p (fees m l n) = ∑ j ∈ range l, (m-j) * padicValNat p (n j)! := by
  rw [fees, val_prod _ _ _ (fun _ => pow_ne_zero _ (Nat.factorial_ne_zero _))]
  exact sum_congr rfl fun j _ => padicValNat.pow _ _

/-- The multiple yields a witness without requiring a search over tables. -/
theorem upper (p m l : ℕ) [Fact p.Prime] (n : ℕ → ℕ) (hℓ : l ≤ m) :
    ∃ d : Table m, ¬ (p : ℤ) ^ (padicValNat p (witness m l n) + 1) ∣ signed (totalTo n (l+1)) d := by
  by_contra! h
  have hw : p ^ (padicValNat p (witness m l n) + 1) ∣ witness m l n := by
    have H := chain_multiple n l hℓ _ h
    unfold witness at *
    exact_mod_cast H
  have := (padicValNat_dvd_iff_le (witness_ne _ _ _)).mp hw
  omega

end Rect
