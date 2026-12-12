/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Permanent
import Rect.Profile

/-!
# The stable exponent and the chain that attains it

The stable exponent is the sum of the costs of rising products, with a new
factor added to the length every p−1 degrees. Its equivalent factorial
description identifies it with the valuation of an explicit multiple.
-/

open Finset AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

def stable (p r : ℕ) := ∑ i ∈ range r, risingVal p (i+1) (i/(p-1))

lemma stable_succ (p r : ℕ) :
    stable p (r+1) = stable p r + risingVal p (r+1) (r/(p-1)) := sum_range_succ _ _

variable {p m r a b : ℕ} [hp : Fact p.Prime]

lemma digit_free (j : ℕ) (hb : b < p) :
    padicValNat p (b+p*j)! = padicValNat p (p*j)! := by
  rw [Nat.add_comm]
  exact padicValNat_factorial_mul_add _ hb

lemma stable_row (a b : ℕ) (hb : b < p) :
    stable p (b + a*(p-1)) + ∑ j ∈ range a, padicValNat p (p*j)! =
      ∑ j ∈ range a, padicValNat p (b + a*(p-1)+j)! := by
  have hp' := hp.out.one_lt
  suffices hs : ∀ c, c ≤ a →
      stable p (c*(p-1)) + ∑ j ∈ range c, padicValNat p (p*j)! =
        ∑ j ∈ range c, padicValNat p (c*(p-1)+j)! →
      ∀ d, d < p → stable p (d+c*(p-1)) + ∑ j ∈ range c, padicValNat p (p*j)! =
        ∑ j ∈ range c, padicValNat p (d+c*(p-1)+j)! by
    suffices h : ∀ c, c ≤ a →
        stable p (c*(p-1)) + ∑ j ∈ range c, padicValNat p (p*j)! =
          ∑ j ∈ range c, padicValNat p (c*(p-1)+j)! from hs _ le_rfl (h a le_rfl) b hb
    intro c hc
    induction c with
    | zero => simp [stable]
    | succ c ih =>
      have h := hs c (by omega) (ih (by omega)) (p-1) (by omega)
      rw [Nat.succ_mul, Nat.add_comm (c*(p-1)), sum_range_succ, sum_range_succ,
        ←add_assoc,h, add_assoc (p-1) (c*(p-1)), add_back, digit_free _ (by omega)]
  intro c _ h₀ d hd
  induction d with
  | zero => simpa only [zero_add] using h₀
  | succ d ih =>
    have hq : (d+c*(p-1))/(p-1) = c := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [show d.succ+c*(p-1) = d+c*(p-1)+1 by omega,stable_succ,hq,
      add_right_comm, ih (by omega), risingVal,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show d+c*(p-1)+1+j = d+c*(p-1)+j+1 by omega,Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _),add_comm]

lemma stable_value (h : r = b + a*(p-1)) (hb : b < p) (m : ℕ) :
    padicValNat p (witness m a (levels p b)) = stable p r := by
  have hcost := val_content p (levels p b) a
  simp_rw [levels_add] at hcost
  rw [total_levels,←h] at hcost
  have hd : ∀ j, padicValNat p (b+p*j)! = padicValNat p (p*j)! :=
    fun j => digit_free j hb
  simp_rw [hd] at hcost
  have hst := stable_row a b hb
  rw [←h] at hst
  have he := Nat.add_right_cancel (hcost.trans hst.symm)
  rw [witness,padicValNat.mul (content_ne _ _) (fees_ne _ _ _),he,val_fees]
  have hz : ∀ j, padicValNat p (levels p b j)! = 0 := by
    intro j
    apply fac_small
    have := hp.out.pos
    unfold levels
    split <;> omega
  simp [hz]

omit hp in
lemma preserve_width {z : ℤ} (h : ∀ d : Table m, z ∣ signed r d)
    {l : ℕ} (hm : m ≤ l) : ∀ d : Table l, z ∣ signed r d := by
  induction l, hm using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    intro d
    exact (dvd_mul_left _ _).trans (contract ih 2 d)

theorem stable_upper (p r m : ℕ) [Fact p.Prime] :
    ∃ M : Table m, ¬(p : ℤ)^(stable p r + 1) ∣ signed r M := by
  let a := r/(p-1)
  let b := r%(p-1)
  have hp' : 1 < p := (Fact.out : p.Prime).one_lt
  have hb : b < p := lt_trans (Nat.mod_lt _ (by omega : 0 < p-1)) (by omega)
  have hr : r = b + a*(p-1) := by
    unfold a b
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div _ _).symm
  by_contra! hd
  obtain ⟨M,hM⟩ := upper p (max m a) a (levels p b) (le_max_right _ _)
  rw [stable_value hr hb,total_levels,←hr] at hM
  exact hM (preserve_width hd (le_max_left m a) M)

end Rect
end
