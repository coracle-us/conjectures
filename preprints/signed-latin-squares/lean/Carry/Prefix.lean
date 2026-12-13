import Carry.Packed
import Carry.Payment
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

def vol (p j : ℕ) (L : List ℕ) := ∑ i ∈ range j, bin p L i
def tax (p j : ℕ) (L : List ℕ) := ∑ i ∈ range j, f p (bin p L i)

lemma prefix_nums (p j : ℕ) (L : List ℕ) :
    Ladder.partialSum (nums p L) j = vol p j L := by
  simp [Ladder.partialSum,vol,sum_range_succ',nums]

lemma vol_cons (p j h : ℕ) (L : List ℕ) :
    vol p j (h::L) = min h (j*(p-1))+p*vol p j L := by
  have he := Ladder.telescope j (p-1) h
  unfold vol
  simp only [bin,dig,sum_add_distrib,mul_sum]
  omega

omit [Fact p.Prime] in
lemma vol_total (hf : Fits p m L) : vol p m L = total p L := by
  induction L with
  | nil => simp [vol,bin,total]
  | cons h L ih =>
    obtain ⟨hh,hL⟩ := fits_cons.mp hf
    rw [vol_cons,ih hL,total,min_eq_left hh]

lemma tax_cons (p j h : ℕ) [Fact p.Prime] (L : List ℕ) :
    tax p j (h::L) = vol p j L + tax p j L := by
  rw [vol,tax,tax,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [bin,ft,Nat.add_mul_div_left _ _ (pp p),Nat.div_eq_of_lt (dig_lt ..),zero_add]
  rfl

lemma exact_state (he : Clear p j c (h::L)) (hc : c ≤ j) :
    (min h (j*(p-1))+c)/p = nextC p j h c := by
  rcases le_or_gt h (j*(p-1)) with hh|hh
  · rw [min_eq_left hh,next_small hh hc]
  have : c=j := he.elim id fun hx =>
    False.elim ((not_le_of_gt hh) (hx h (by simp)))
  subst c
  rw [min_eq_right hh.le,next_full hh.le,normal,Nat.mul_div_cancel _ (pp p)]

lemma state_le (h : ℕ) (hc : c ≤ j) :
    (min h (j*(p-1))+c)/p ≤ nextC p j h c := by
  rw [←next_small (min_le_right ..) hc,nextC,nextC]
  exact min_le_min le_rfl (Nat.div_le_div_right (Nat.add_le_add_right (min_le_left ..) _))

lemma prefix_bound (p j : ℕ) [Fact p.Prime] (L : List ℕ) (hc : c ≤ j) :
    f p (vol p j L+c) ≤ tax p j L + score p j L c := by
  induction L generalizing c with
  | nil => simp [score,vol,tax,bin,f]
  | cons h L ih =>
    rw [vol_cons,f_split,T,tax_cons,score]
    have hx := state_le (p:=p) h hc
    have hi := ih (next_le p j h c)
    have hm := f_mono p (Nat.add_le_add_left hx (vol p j L))
    omega

lemma prefix_eq (ha : Tame p L) (hc : c ≤ j) (he : Clear p j c L) :
    f p (vol p j L+c) = tax p j L + score p j L c := by
  induction L generalizing c with
  | nil => simp [score,vol,tax,bin,f]
  | cons h L ih =>
    rw [vol_cons,f_split,T,tax_cons,score,exact_state he hc,
      ih (tail_tame ha) (next_le ..) (clear_tail ha he)]
    omega

lemma sum_tax (p m : ℕ) (L : List ℕ) :
    ∑ j ∈ range m, tax p j L =
      ∑ j ∈ range (m+1), (m-j)*f p (nums p L j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (n:=m+1)]
    have ht : tax p m L = ∑ i ∈ range (m+1), f p (nums p L i) := by
      simp [sum_range_succ',tax,nums,f]
    rw [ht,Nat.sub_self,zero_mul,add_zero,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show m+1-i = m-i+1 by have := mem_range.mp hi;omega,Nat.succ_mul]

def bill (p m : ℕ) (L : List ℕ) := padicValNat p
  (Ladder.multiple (total p L) m (nums p L))

lemma bill_eq (hf : Fits p m L) :
    bill p m L + ∑ j ∈ range m, f p (vol p j L+j) =
      base p m (total p L) + ∑ j ∈ range m, tax p j L := by
  let n := nums p L
  have ht : Ladder.partialSum n m = total p L := (prefix_nums p m L).trans (vol_total hf)
  have hd := Rect.val_content p n m
  change _ + ∑ j ∈ range m, f p (Ladder.partialSum (nums p L) j+j) =
    ∑ j ∈ range m, f p (Ladder.partialSum n m+j) at hd
  simp only [ht,prefix_nums] at hd
  unfold bill
  rw [show Ladder.multiple (total p L) m (nums p L) = Rect.witness m m n from
        ht ▸ Ladder.multiple_eq m n,Rect.witness,padicValNat.mul (Rect.content_ne _ _)
          (Rect.fees_ne _ _ _),Rect.val_fees,sum_tax]
  rw [add_right_comm,hd]
  rfl

lemma bill_bound (hf : Fits p m L) :
    base p m (total p L) ≤ bill p m L + gain p m L := by
  have he := sum_le_sum (s:=range m) fun j _ => prefix_bound p j L le_rfl
  rw [sum_add_distrib] at he
  have hq := bill_eq hf
  unfold gain
  omega

lemma bill_exact (hf : Fits p m L) (ha : Tame p L) :
    bill p m L + gain p m L = base p m (total p L) := by
  have he := sum_congr (s₁:=range m) rfl fun j _ => prefix_eq ha (le_refl j) (Or.inl rfl)
  rw [sum_add_distrib] at he
  have hq := bill_eq hf
  unfold gain
  omega

end Carry
