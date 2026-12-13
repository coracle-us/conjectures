import Carry.Slope
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A B : List ℕ}
variable [Fact p.Prime]

lemma lower_room (hm : 0 < m) (he : opt p m r = price p m n x)
    (hr : n+x=r) : x*(p-1) ≤ n := by
  cases x with
  | zero => simp
  | succ x =>
    by_contra! h
    have hx : n/(p-1) ≤ x := Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (pt p)).mpr h)
    have h1 := T_mono p hx
    rw [T,T] at h1
    have h2 := (slopes p hm x).1
    have h3 := opt_add p m (n+1) x
    rw [show n+1+x=r by omega,he,price_left] at h3
    have h4 := price_right p m n x
    rw [T] at h3
    omega

lemma clamp (hm : 0 < m) (he : opt p m r = price p m n x) (hr : n+x=r) :
    ∃ k y, k+y=r ∧ opt p m r = price p m k y ∧ y*(p-1) ≤ k ∧ k ≤ (y+m)*(p-1) := by
  induction n generalizing x with
  | zero => exact ⟨0,x,hr,he,lower_room hm he hr,Nat.zero_le _⟩
  | succ n ih =>
    rcases le_or_gt (n+1) ((x+m)*(p-1)) with hk|hk
    · exact ⟨_,x,hr,he,lower_room hm he hr,hk⟩
    have hh : x+m ≤ n/(p-1) := (Nat.le_div_iff_mul_le (pt p)).mpr
      (Nat.le_of_lt_succ hk)
    have h1 := T_mono p hh
    rw [T,T] at h1
    have h2 := (slopes p hm x).2
    have h3 := opt_add p m n (x+1)
    rw [show n+(x+1)=r by omega] at h3
    have h4 := price_right p m n x
    rw [price_left,T] at he
    exact ih (x:=x+1) (by omega) (by omega)

lemma branch_opt (p : ℕ) [Fact p.Prime] (hm : 0 < m) (r : ℕ) :
    ∃ h x, h ≤ m*(p-1) ∧ h+p*x=r ∧
      opt p m r = price p m (h+x*(p-1)) x := by
  obtain ⟨n,x,hr,he⟩ := opt_min p m r
  obtain ⟨k,y,hk,hd,h1,h2⟩ := clamp hm he hr
  rw [add_mul] at h2
  refine ⟨k-y*(p-1),y,by omega,?_,?_⟩
  · rw [←add_back p y]
    omega
  rwa [Nat.sub_add_cancel h1]

lemma energy_above (hf : Fits p m L) :
    opt p m (total p L) ≤ energy p m L + F p (total p L) := by
  induction L with
  | nil => simp [total,opt_zero]
  | cons h L ih =>
    obtain ⟨hh,hL⟩ := fits_cons.mp hf
    have hx := opt_add p m (h+total p L*(p-1)) (total p L)
    rw [add_assoc,add_back,price] at hx
    rw [energy_cons hh,total]
    exact hx.trans (Nat.add_le_add_left (ih hL) _)

lemma energy_at (p : ℕ) [Fact p.Prime] (hm : 0 < m) (r : ℕ) :
    ∃ L, Fits p m L ∧ total p L = r ∧ energy p m L + F p r = opt p m r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · exact ⟨[],by simp [Fits],hr.symm,by simp [hr,F,energy_nil,opt_zero]⟩
    obtain ⟨h,x,hh,hx,ho⟩ := branch_opt p hm r
    have hl : x < r := by
      have hy : x ≤ x*(p-1) := Nat.le_mul_of_pos_right _ (pt p)
      rw [←add_back] at hx
      omega
    obtain ⟨L,hL,hxL,he⟩ := ih x hl
    have ht : total p (h::L) = r := by rw [total,hxL,hx]
    refine ⟨h::L,fits_cons.mpr ⟨hh,hL⟩,ht,?_⟩
    rw [ho,←ht,energy_cons hh,hxL,he,price]

lemma exact_opt (hm : 0 < m) :
    (∀ D : Ladder.Board m, (p:ℤ)^z ∣ Ladder.divided r D) ↔
      z + F p r ≤ opt p m r := by
  rw [exact_energy hm]
  constructor
  · intro hd
    obtain ⟨L,hL,ht,he⟩ := energy_at p hm r
    rw [←he]
    exact Nat.add_le_add_right (hd L hL ht) _
  intro hz L hf ht
  have hq := energy_above hf
  rw [ht] at hq
  omega

end Carry
