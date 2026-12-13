import Carry.Basic
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N : List ℕ}
variable [Fact p.Prime]

/-- It suffices for exactness that the incoming state is full, or that
the current threshold will never again be exceeded. -/
def Clear (p j c : ℕ) (L : List ℕ) : Prop :=
  c = j ∨ ∀ b ∈ L, b ≤ j*(p-1)

lemma clear_tail (ha : Tame p (h::L)) (he : Clear p j c (h::L)) :
    Clear p j (nextC p j h c) L := by
  rcases he with rfl|he
  · rcases le_or_gt (c*(p-1)) h with hh|hh
    · exact Or.inl (next_full hh)
    exact Or.inr (all_small ha hh)
  exact Or.inr fun b hb => he b (List.mem_cons_of_mem _ hb)

lemma drop_small (hh : h ≤ j*(p-1)) : drop p j (h+p*x) x = 0 := by
  rw [drop,f_split]
  have hb : (h+j)/p ≤ j := (next_small hh le_rfl) ▸ next_le p j h j
  exact Nat.sub_eq_zero_of_le (T_mono p (Nat.add_le_add_left hb _))

lemma drop_large (hh : j*(p-1) ≤ h) :
    drop p j (h+p*x) x + T p (x+j) = f p (h+p*x+j) := by
  rw [drop,f_split]
  have hb : j ≤ (h+j)/p := by
    rw [Nat.le_div_iff_mul_le (pp p),←normal]
    omega
  exact Nat.sub_add_cancel (T_mono p (Nat.add_le_add_left hb _))

lemma pay_bound (p j : ℕ) [Fact p.Prime] (L : List ℕ) (hc : c ≤ j) :
    f p (total p L+c) ≤ pay p j L + score p j L c := by
  induction L generalizing c with
  | nil => simp [total,pay,score]
  | cons h L ih =>
    rw [pay,score,total]
    have hi := ih (next_le p j h c)
    rcases le_or_gt ((h+c)/p) j with hd|hd
    · rw [f_split,T]
      rw [nextC,min_eq_right hd] at hi ⊢
      omega
    · have hx := (f_mono p (Nat.add_le_add_left hc (h+p*total p L)))
      have hh : j*(p-1) ≤ h := by
        have := (Nat.le_div_iff_mul_le (pp p)).mp hd.le
        have := normal p j
        omega
      rw [nextC,min_eq_left hd.le] at hi ⊢
      have hq := drop_large (x:=total p L) hh
      rw [T] at hq
      omega

lemma pay_eq (ha : Tame p L) (hc : c ≤ j) (he : Clear p j c L) :
    pay p j L + score p j L c = f p (total p L+c) := by
  induction L generalizing c with
  | nil => simp [total,pay,score]
  | cons h L ih =>
    have hi := ih (tail_tame ha) (next_le p j h c) (clear_tail ha he)
    rw [pay,score,total]
    rcases le_or_gt h (j*(p-1)) with hh|hh
    · rw [drop_small hh,f_split,T]
      rw [next_small hh hc] at hi ⊢
      omega
    · have : c = j := he.elim id fun hx => False.elim
        ((not_le_of_gt hh) (hx h (by simp)))
      subst c
      rw [next_full hh.le] at hi ⊢
      have hq := drop_large (x:=total p L) hh.le
      rw [T] at hq
      omega

lemma energy_bound (p m : ℕ) [Fact p.Prime] (L : List ℕ) :
    base p m (total p L) ≤ energy p m L + gain p m L := by
  rw [energy,gain,←sum_add_distrib]
  exact sum_le_sum fun _ _ => pay_bound _ _ _ le_rfl

lemma energy_eq (m : ℕ) (ha : Tame p L) :
    energy p m L + gain p m L = base p m (total p L) := by
  rw [energy,gain,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => pay_eq ha le_rfl (Or.inl rfl)
end Carry
