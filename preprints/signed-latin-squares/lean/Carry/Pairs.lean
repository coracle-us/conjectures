import Carry.Residue
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]
variable {S D : Finset ℤ} {u' v' y' x' : ℤ}

def ppair (p : ℕ) (S : Finset ℤ) :=
  ∑ x ∈ S, ∑ y ∈ S, if y < x then padicValInt p (x-y) else 0
def ptcost (p m : ℕ) (S : Finset ℤ) :=
  m * (∑ x ∈ S, padicValInt p x) + ppair p S

lemma pair_insert (p : ℕ) (hx : ∀ y ∈ S, y < x') :
    ppair p (insert x' S) = (∑ y ∈ S, padicValInt p (x'-y)) + ppair p S := by
  have hn : x' ∉ S := fun h => lt_irrefl _ (hx x' h)
  unfold ppair
  rw [sum_insert hn,sum_insert hn,ite_eq_right (lt_irrefl _),zero_add]
  congr 1
  · exact sum_congr rfl fun y hy => ite_eq_left (hx y hy)
  apply sum_congr rfl
  intro y hy
  rw [sum_insert hn,ite_eq_right (not_lt_of_ge (hx y hy).le),zero_add]

lemma plus_pairs (p : ℕ) (S : Finset ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, if y < x then 1 + padicValInt p (x-y) else 0) =
      S.card.choose 2 + ppair p S := by
  induction S using Finset.induction_on_max with
  | empty => simp [ppair]
  | insert x S hx ih =>
    have hn : x ∉ S := fun h => lt_irrefl _ (hx x h)
    rw [sum_insert hn,sum_insert hn,ite_eq_right (lt_irrefl _),zero_add,
      card_insert_of_notMem hn,Nat.choose_succ_succ,Nat.choose_one_right,
      show Nat.succ 1 = 2 from rfl,pair_insert p hx]
    have h1 : (∑ y ∈ S, if y < x then 1 + padicValInt p (x-y) else 0) =
        ∑ y ∈ S, (1 + padicValInt p (x-y)) :=
      sum_congr rfl fun y hy => ite_eq_left (hx y hy)
    have h2 (a : ℤ) (ha : a ∈ S) :
        (∑ y ∈ insert x S, if y < a then 1+padicValInt p (a-y) else 0) =
          ∑ y ∈ S, if y < a then 1+padicValInt p (a-y) else 0 := by
      rw [sum_insert hn,ite_eq_right (not_lt_of_ge (hx a ha).le),zero_add]
    rw [h1,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_congr rfl h2,ih]
    omega

lemma pair_class (hi : i < p) (x' : ℤ) (S : Finset ℤ) :
    (∑ y ∈ S, if y < node p i x' then padicValInt p (node p i x'-y) else 0) =
      ∑ y ∈ part p S i, if y < x' then 1+padicValInt p (x'-y) else 0 := by
  rw [class_sum p S,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · apply sum_congr rfl
    intro y _
    simp only [node_lt]
    split
    · exact node_diff p i ‹_›
    rfl
  intro j hj hne
  apply sum_eq_zero
  intro y _
  split
  · exact disj_res (by rwa [res_node hi,res_node (mem_range.mp hj),ne_comm])
  rfl

lemma pairs (p : ℕ) [Fact p.Prime] (S : Finset ℤ) :
    ppair p S = ∑ i ∈ range p, ((part p S i).card.choose 2 + ppair p (part p S i)) := by
  rw [ppair,class_sum p S]
  apply sum_congr rfl
  intro i hi
  rw [←plus_pairs]
  exact sum_congr rfl fun x _ => pair_class (mem_range.mp hi) x S

lemma point_terms (p : ℕ) [Fact p.Prime] (hS : 0 ∉ S) :
    (∑ x ∈ S, padicValInt p x) = (part p S 0).card + ∑ x ∈ part p S 0, padicValInt p x := by
  rw [class_sum p S,sum_eq_single_of_mem 0 (mem_range.mpr (pp p))]
  · have he (x : ℤ) (hx : x ∈ part p S 0) :
        padicValInt p (node p 0 x) = 1 + padicValInt p x := by
      have hn : x ≠ 0 := fun he => hS ((part_zero p S).mp (he ▸ hx))
      rw [node,Nat.cast_zero,zero_add,padicValInt.mul (ip_ne p) hn,padicValInt_self]
    rw [sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  intro i hi he
  exact sum_eq_zero fun x _ => unit_res (by rwa [res_node (mem_range.mp hi)])

lemma separate (p : ℕ) [Fact p.Prime] {α : Type} [AddCommMonoid α] (g : ℕ → α) :
    (∑ i ∈ range p, g i) = (∑ i ∈ range (p-1), g (i+1)) + g 0 := by
  have he : p-1+1=p := by have := pp p;omega
  conv => lhs; arg 1; rw [←he]
  rw [sum_range_succ']

lemma pt_split (p m : ℕ) [Fact p.Prime] (hS : 0 ∉ S) :
    ptcost p m S =
    (∑ i ∈ range (p-1), ((part p S (i+1)).card.choose 2 + ppair p (part p S (i+1)))) +
      m*(part p S 0).card + (part p S 0).card.choose 2 + ptcost p m (part p S 0) := by
  rw [ptcost,point_terms p hS,mul_add,pairs p S,separate p,ptcost]
  omega

end Carry
