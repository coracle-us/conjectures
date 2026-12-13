import Carry.Straight
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma stable_value (p r : ℕ) [Fact p.Prime] :
    Rect.stable p r + F p r = V p r := by
  rw [F,V,Rect.stable,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_comm, f,Rect.stable_increment,T,f,add_comm]

lemma stable_base (p a b : ℕ) [Fact p.Prime] (hb : b < p) :
    Rect.stable p (b+a*(p-1)) + J p a = base p a (b+a*(p-1)) := by
  have he := Rect.stable_row (p:=p) a b hb
  have hh (j : ℕ) : padicValNat p (p*j)! = T p j := by
    rw [padicValNat_factorial_mul,T,f,add_comm]
  simp only [hh] at he
  exact he

lemma stable_diff (p a b : ℕ) [Fact p.Prime] (hb : b < p) :
    ∑ j ∈ range a, drop p j (b+a*(p-1)) 0 = Rect.stable p (b+a*(p-1)) := by
  apply Nat.add_right_cancel (m:=J p a)
  rw [stable_base _ _ _ hb,J,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [drop,zero_add]
  apply Nat.sub_add_cancel
  rw [ft]
  apply T_mono
  rw [Nat.le_div_iff_mul_le (pp p),←normal]
  have := Nat.mul_le_mul_right (p-1) (mem_range.mp hj).le
  omega

lemma drop_small_base (hh : h ≤ j*(p-1)) : drop p j h 0 = 0 := by
  simpa using (drop_small (x:=0) hh)

lemma drop_sum (hm : h ≤ m*(p-1)) :
    ∑ j ∈ range m, drop p j h 0 = Rect.stable p h := by
  let a := h/(p-1)
  let b := h%(p-1)
  have hr : h = b+a*(p-1) := by
    unfold a b
    rw [mul_comm]
    exact (Nat.mod_add_div _ _).symm
  have hb : b < p := by
    have hh := Nat.mod_lt h (pt p)
    unfold b
    omega
  have ha : a ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (pt p)
    omega
  have he : ∑ j ∈ range a, drop p j h 0 = Rect.stable p h := by
    rw [hr]
    exact stable_diff p a b hb
  rw [←he]
  symm
  apply sum_subset (range_mono ha)
  intro j _ hj
  have hl : a ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
  rcases eq_or_lt_of_le hl with rfl|hle
  · -- At the residue slot h can exceed a*t by fewer than p units.
    rw [hr,drop,zero_add,add_assoc,normal,mul_comm a]
    rw [f,Rect.digit_free _ hb,padicValNat_factorial_mul,T,f,add_comm]
    omega
  apply drop_small_base
  have := Nat.mul_le_mul_right (p-1) hle
  rw [Nat.succ_mul] at this
  omega

lemma add_back (p x : ℕ) [Fact p.Prime] : x*(p-1) + x = p*x :=
  (normal p x).trans (mul_comm x p)

lemma left_segment (hl : x*(p-1) ≤ u) :
    (∑ j ∈ range x, drop p j u 0) + J p x + F p u = F p (u+x) := by
  have he : (∑ j ∈ range x, drop p j u 0) + J p x = base p x u := by
    rw [J,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [drop,zero_add]
    apply Nat.sub_add_cancel
    rw [ft]
    apply T_mono
    rw [Nat.le_div_iff_mul_le (pp p),←normal]
    have := Nat.mul_le_mul_right (p-1) (mem_range.mp hj).le
    omega
  rw [he,add_comm,F,F,sum_range_add]
  rfl

lemma edge_sum (hf : h ≤ m*(p-1)) (x : ℕ) :
    (∑ j ∈ range m, drop p j (h+p*x) x) + F p (h+p*x) =
      V p (h+x*(p-1)) + J p x := by
  let u := h+x*(p-1)
  have hu : u+x = h+p*x := by rw [show u=h+x*(p-1) from rfl,add_assoc,add_back]
  have hb : u ≤ (x+m)*(p-1) := by
    rw [add_mul]
    unfold u
    omega
  have hh := drop_sum hb
  rw [sum_range_add] at hh
  have hd (j : ℕ) : drop p (x+j) u 0 = drop p j (h+p*x) x := by
    rw [drop,drop,zero_add,←add_assoc,hu]
  simp only [hd] at hh
  have ht := left_segment (p:=p) (u:=u) (x:=x) (Nat.le_add_left _ _)
  rw [hu] at ht
  have hq := stable_value p u
  change _ = V p u + _
  omega

lemma J_eq (p r : ℕ) : J p r = r.choose 2 + F p r := by
  induction r with
  | zero => simp [J,F]
  | succ r ih =>
    unfold J F at *
    rw [sum_range_succ,sum_range_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right,T,show Nat.succ 1 = 2 from rfl]
    omega

lemma energy_cons (hf : h ≤ m*(p-1)) (L : List ℕ) :
    energy p m (h::L) + F p (total p (h::L)) =
    V p (h+total p L*(p-1)) + m*total p L + (total p L).choose 2 +
      (energy p m L + F p (total p L)) := by
  have he := edge_sum hf (total p L)
  rw [J_eq] at he
  unfold energy
  simp only [pay,total,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  omega

lemma energy_nil (p m : ℕ) : energy p m [] = 0 := by simp [energy,pay]

end Carry
