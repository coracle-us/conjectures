import Rotation.Split
/-!
# The parallel arc theorem in the ideal (p,X^p−X)
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv Polynomial
variable {p : ℕ} [Fact p.Prime] {B R F V : Type}
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F]

theorem bundles (g : B → V × V) (e : R → V × V) (b : R → ZMod p)
    (l : Forms p R F) :
    ∑ z, weight g e b l z ∈ jet p ^ (Fintype.card B + Fintype.card F) := by
  classical
  induction m : Fintype.card B using Nat.strong_induction_on generalizing B with
  | h m ih =>
    subst m
    refine sum_mem_of_fixed (G:=Shifts p B F) (S:=States p B R F)
      univ translate translate_add translate_zero (fun _ _ _ => mem_univ _)
      (weight g e b l) _ (fun x _ => translate_mass g e b l x) ?_
    rintro ⟨d,a⟩ hne
    by_cases h : a = 0
    · subst a
      rw [parts_sum]
      have hd : d ≠ 0 := fun eq => hne (Prod.ext eq rfl)
      obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! hj
        exact hd (funext hj)
      have lt : Fintype.card (Stay d) < Fintype.card B :=
        Fintype.card_subtype_lt (p:=fun i => ¬d i≠0) (not_not.mpr hi)
      have hs : Fintype.card B + Fintype.card F =
          Fintype.card (Live d) + (Fintype.card (Stay d) + Fintype.card F) := by
        have le := Fintype.card_subtype_le (fun i => d i≠0)
        unfold Live Stay
        rw [Fintype.card_subtype_compl (fun i => d i≠0)]
        omega
      rw [hs,pow_add]
      exact Ideal.mul_mem_mul (live_mass _ _) (ih _ lt (fun i : Stay d => g i) rfl)
    · rw [fixedSum, sum_eq_zero]
      · exact Ideal.zero_mem _
      · intro x _
        split_ifs with eq
        · exact (h ((translate_fixed _ _).mp eq).2).elim
        · rfl

end Rotation
