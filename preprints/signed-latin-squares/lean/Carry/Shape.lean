import Carry.Basic
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat
variable {p r m n h a b k i j x y z u v w t c d e s q : ℕ}
variable {L M N A : List ℕ}

lemma first_high (he : ∃ b ∈ L, k < b) :
    ∃ M b N, L = M ++ b::N ∧ k < b ∧ ∀ x ∈ M, x ≤ k := by
  induction L with
  | nil => simp at he
  | cons h L ih =>
    rcases lt_or_ge k h with hh|hh
    · exact ⟨[],h,L,rfl,hh,by simp⟩
    obtain ⟨b,hb,hk⟩ := he
    have : b ∈ L := (List.mem_cons.mp hb).resolve_left (by omega)
    obtain ⟨M,b,N,rfl,hb,ha⟩ := ih ⟨b,this,hk⟩
    exact ⟨h::M,b,N,rfl,hb,List.forall_mem_cons.mpr ⟨hh,ha⟩⟩

lemma first_low (he : Cross k L) :
    ∃ A a M, L = A ++ a::M ∧ a < k ∧ (∀ x ∈ A, k ≤ x) ∧ ∃ b ∈ M, k < b := by
  induction L with
  | nil =>
    obtain ⟨X,a,Y,h,_⟩ := he
    simp at h
  | cons h L ih =>
    rcases (cross_cons ..).mp he with ⟨hs,hb⟩|he
    · exact ⟨[],h,L,rfl,hs,by simp,hb⟩
    obtain ⟨A,a,M,rfl,ha,hA,b,hb,hk⟩ := ih he
    rcases lt_or_ge h k with hh|hh
    · exact ⟨[],h,_,rfl,hh,by simp,b,by simp [hb],hk⟩
    exact ⟨h::A,a,M,rfl,ha,List.forall_mem_cons.mpr ⟨hh,hA⟩,b,hb,hk⟩

lemma before_high (hs : ¬ Cross s (A ++ b::N)) (hb : s < b) :
    ∀ x ∈ A, s ≤ x := by
  intro x hx
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hx
  by_contra! h
  exact hs ⟨U,x,V++b::N,by simp, h,b,by simp,hb⟩

def Pinch (p j a b : ℕ) (A M : List ℕ) : Prop :=
  a < j*(p-1) ∧ j*(p-1) < b ∧ (∀ x ∈ A, j*(p-1) ≤ x) ∧
    (j-1)*(p-1) ≤ a ∧ ∀ x ∈ M, (j-1)*(p-1) ≤ x ∧ x ≤ j*(p-1)

lemma bad_shape (he : ¬ Tame p L) :
    ∃ j A a M b N, L = A ++ a::(M ++ b::N) ∧ Pinch p j a b A M := by
  classical
  unfold Tame at he
  push Not at he
  let j := Nat.find he
  obtain ⟨A,a,K,rfl,ha,hA,hk⟩ := first_low (Nat.find_spec he)
  obtain ⟨M,b,N,rfl,hb,hM⟩ := first_high hk
  have hj : 0 < j := Nat.pos_of_ne_zero fun h => by
    change a < j*(p-1) at ha
    simp [h] at ha
  have hs := Nat.find_min he (show j-1 < j by omega)
  have hx := before_high (A:=A++a::M) (b:=b) (N:=N)
      (by simpa using hs)
      (lt_of_le_of_lt (Nat.mul_le_mul_right (p-1) (Nat.sub_le j 1)) hb)
  exact ⟨j,A,a,M,b,N,rfl,ha,hb,hA,hx a (by simp),
    fun x h => ⟨hx x (by simp [h]),hM x h⟩⟩

lemma fits_cons : Fits p m (a::L) ↔ a ≤ m*(p-1) ∧ Fits p m L :=
  List.forall_mem_cons

lemma fits_append : Fits p m (L++M) ↔ Fits p m L ∧ Fits p m M := by
  simp [Fits,or_imp,forall_and]

def liftRun (p : ℕ) (L : List ℕ) := L.map fun x => x + (p-1)

lemma lift_cons (p x : ℕ) (L : List ℕ) :
    liftRun p (x::L) = (x+(p-1))::liftRun p L := rfl

lemma run_total (p b : ℕ) (M N : List ℕ) [Fact p.Prime] (hb : 0 < b) :
    total p (M++b::N) = 1 + total p (liftRun p M ++ (b-1)::N) := by
  induction M with
  | nil => simp [liftRun,total];omega
  | cons x M ih =>
    rw [List.cons_append,lift_cons,List.cons_append,total,total,ih,Nat.mul_add,Nat.mul_one]
    have := pp p
    omega

lemma prefix_total (A : List ℕ) (he : total p M = total p N) :
    total p (A++M) = total p (A++N) := by
  induction A with
  | nil => exact he
  | cons x A ih => simp only [List.cons_append,total,ih]

lemma edit_total (p : ℕ) [Fact p.Prime] (A M N : List ℕ) (a : ℕ) (hb : 0 < b) :
    total p (A++a::(M++b::N)) =
    total p (A++(a+p)::(liftRun p M ++ (b-1)::N)) := by
  apply prefix_total
  rw [total,total,run_total p b M N hb,Nat.mul_add,Nat.mul_one,add_assoc]

lemma edit_fits (he : Pinch p j a b A M) (hf : Fits p m (A++a::(M++b::N))) :
    j < m ∧ Fits p m (A++(a+p)::(liftRun p M ++ (b-1)::N)) := by
  simp only [fits_append,fits_cons] at hf ⊢
  obtain ⟨hA,_,_,hb,hN⟩ := hf
  obtain ⟨ha,hj,_,_,hM⟩ := he
  have ht : j < m := lt_of_not_ge fun h =>
    (Nat.not_lt.mpr (hb.trans (Nat.mul_le_mul_right _ h))) hj
  have hh := Nat.mul_le_mul_right (p-1) ht
  rw [Nat.succ_mul] at hh
  refine ⟨ht,hA,by omega,?_,by omega,hN⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact (Nat.add_le_add_right (hM y hy).2 _).trans hh
end Carry
