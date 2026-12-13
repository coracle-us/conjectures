import Summit.Digits
import Summit.Weights
/-!
# Keeping the low digit through a second translation
-/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]

def W (s : Big p) : ℤ[X] := X ^ count s

lemma W_up (a : ZMod p) : W (up p a) = wt a := by
  rw [W,count_up,wt]
  split <;> simp [pow_mul]

lemma W_other {c : Big p} (hc : lo p c ≠ 0) (z : ZMod p) :
    W (c+up p z) = W c := by
  rw [W,count_add hc,W]

lemma sumMod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ u : ZMod p, u = 0 := by
  have e : (∑ u : ZMod p, -u) = ∑ u : ZMod p, u := Equiv.sum_comp (Equiv.neg _) id
  rw [sum_neg_distrib] at e
  have hh : (2:ZMod p) ≠ 0 := by
    have hl := hp.out.two_le
    exact_mod_cast (show (↑(2:ℕ):ZMod p) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply (mul_eq_zero.mp (show (2:ZMod p)*(∑ u : ZMod p, u) = 0 from ?_)).resolve_left hh
  rw [two_mul]
  exact neg_eq_iff_add_eq_zero.mp e

def loaded (c : Big p) (a s b : ZMod p) : ℤ[X] :=
  if s=0 then ∏ u : ZMod p, W (c+up p (b+a*u))
  else W ((p:Big p)*c+up p (a*∑ u : ZMod p, u))

lemma loaded_up (d a s b : ZMod p) :
    loaded (up p d) a s b = packet a s (d+b) := by
  rw [loaded,packet,p_up,zero_add,W_up]
  simp only [← map_add,W_up,lifted,add_assoc]

lemma loaded_other {c : Big p} (hp2 : p ≠ 2) (hc : lo p c ≠ 0) (a s b : ZMod p) :
    loaded c a s b = (W c)^p := by
  rw [loaded,sumMod p hp2,mul_zero,map_zero,add_zero]
  split
  · simp only [W_other hc,prod_const,card_univ,ZMod.card]
  · rw [W,W,count_p hc,pow_mul]

variable {U : Type} [AddCommGroup U] [Module (ZMod p) U]
lemma acts_W (c : Big p) (l : U →ₗ[ZMod p] ZMod p) :
    Acts p (fun x => W (c+up p (l x))) := by
  by_cases hc : lo p c = 0
  · obtain ⟨d,rfl⟩ := digits hc
    simp only [← map_add,W_up]
    exact acts_wt l d
  · simp only [W_other hc]
    exact acts_const _

lemma acts_loaded (hp2 : p ≠ 2) (c : Big p) (a : ZMod p) (s b : U →ₗ[ZMod p] ZMod p) :
    Acts p (fun x => loaded c a (s x) (b x)) := by
  by_cases hc : lo p c = 0
  · obtain ⟨d,rfl⟩ := digits hc
    simp only [loaded_up]
    exact acts_packet _ _ _ _
  · simp only [loaded_other hp2 hc]
    exact acts_const _

end Summit
