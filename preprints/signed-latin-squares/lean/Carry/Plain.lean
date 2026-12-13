import Carry.Pairs
import Carry.Even
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]
variable {S D : Finset ℤ} {u' v' y' x' : ℤ}

lemma pair_lower (p : ℕ) [Fact p.Prime] (S : Finset ℤ) : F p S.card ≤ ppair p S := by
  generalize he : ppair p S = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rw [pairs p S] at he
    rw [←layer_p]
    apply le_trans (layer_le p (pp p) (fun i => (part p S i).card) (class_card p S).symm)
    rw [←he]
    apply sum_le_sum
    intro i hi
    rw [J_eq]
    apply Nat.add_le_add_left
    by_cases hc : 2 ≤ (part p S i).card
    · have hx := single_le_sum
        (f:=fun j => (part p S j).card.choose 2 + ppair p (part p S j))
        (fun _ _ => Nat.zero_le _) hi
      have hd := Nat.choose_pos hc
      exact ih _ (by omega) _ rfl
    have hs := show (part p S i).card = 0 ∨ (part p S i).card = 1 by omega
    rcases hs with hs|hs <;> simp [F,hs,f]

def consecutive (n : ℕ) := (range n).image (fun i : ℕ => (i:ℤ))

lemma consecutive_card (n : ℕ) : (consecutive n).card = n := by
  rw [consecutive,card_image_of_injective _ (by intro a b h;exact Int.ofNat_inj.mp h),card_range]

lemma consecutive_sum (p n : ℕ) [Fact p.Prime] :
    ∑ y ∈ consecutive n, padicValInt p ((n:ℤ)-y) = f p n := by
  have hinj : Function.Injective (fun i : ℕ => (i:ℤ)) := by intro a b h;exact Int.ofNat_inj.mp h
  rw [consecutive,sum_image hinj.injOn]
  have hs := Rect.rising_factorial p 0 n
  simp [Rect.risingVal] at hs
  rw [f,←hs,←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show (n:ℤ)-↑(n-1-i) = ((1+i:ℕ):ℤ) by omega,padicValInt.of_nat]

lemma pair_seq (p n : ℕ) [Fact p.Prime] : ppair p (consecutive n) = F p n := by
  induction n with
  | zero => simp [consecutive,ppair,F]
  | succ n ih =>
    have he : consecutive (n+1) = insert (n:ℤ) (consecutive n) := by
      simp [consecutive,range_add_one]
    have hs (y : ℤ) (hy : y ∈ consecutive n) : y < (n:ℤ) := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact_mod_cast mem_range.mp hi
    rw [he,pair_insert p hs,consecutive_sum,ih,F,F,sum_range_succ,add_comm]

lemma part_size (p : ℕ) [Fact p.Prime] (S : Finset ℤ) :
    (∑ i ∈ range (p-1), (part p S (i+1)).card) + (part p S 0).card = S.card := by
  conv => rhs; rw [class_card p S,separate p]

lemma part_le (p : ℕ) [Fact p.Prime] (S : Finset ℤ) : (part p S 0).card ≤ S.card :=
  (part_size p S) ▸ (Nat.le_add_left _ _)

lemma pt_lower (p m : ℕ) [Fact p.Prime] (hS : 0 ∉ S) :
    V p (S.card-(part p S 0).card) + m*(part p S 0).card +
    (part p S 0).card.choose 2 + ptcost p m (part p S 0) ≤ ptcost p m S := by
  rw [pt_split p m hS]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have he := part_size p S
  refine (layer_le p (pt p) (fun j => (part p S (j+1)).card) (by omega :
      (∑ i ∈ range (p-1), (part p S (i+1)).card) =
        S.card - (part p S 0).card)).trans ?_
  apply sum_le_sum
  intro i _
  rw [J_eq]
  exact Nat.add_le_add_left (pair_lower p _) _
end Carry
