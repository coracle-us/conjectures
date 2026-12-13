import Cube.Statement
import Cube.Depth
/-! Degree balance and reflection of the two opposite products. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
open Leading
variable {R S : Type} [CommRing R] [CommRing S] {φ : ℤ[X] →+* R}
variable {x a b : R} {l : List ℕ}

open AlonTarsiOrders CubeSheet
variable {d r i q : ℕ} {z : ℤ}

def weights (p : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], m => (m.choose 2,0)
  | u::l, m =>
    let a := weights p l (m+p*u)
    let b := weights p l m
    (a.1+b.2,a.2+b.1)

def width (p : ℕ) (l : List ℕ) (m : ℕ) : ℤ :=
  ((weights p l m).1:ℤ)-(weights p l m).2

lemma width_cons (p m u : ℕ) (l : List ℕ) :
    width p (u::l) m = width p l (m+p*u) - width p l m := by
  simp only [width,weights,Nat.cast_add]
  ring

lemma width_one (p m u : ℕ) : width p [u] m = ((p*u).choose 2:ℤ)+(m:ℤ)*(p*u) := by
  simp only [width,weights,triangle,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
  ring

lemma width_two (p m u v : ℕ) : width p [u,v] m = (p:ℤ)*u*(p*v) := by
  rw [width_cons,width_one,width_one,Nat.cast_add,Nat.cast_mul]
  ring

lemma width_zero (h : 3 ≤ l.length) (p m : ℕ) : width p l m=0 := by
  induction l generalizing m with
  | nil => simp at h
  | cons u l ih =>
    rw [width_cons]
    by_cases hh : 3 ≤ l.length
    · rw [ih hh,ih hh,sub_self]
    match l with
    | [] | [_] => simp at h
    | [v,w] => rw [width_two,width_two,sub_self]
    | _::_::_::_ => simp at hh

lemma balance_degree (h : 3 ≤ l.length) (p m : ℕ) :
    (weights p l m).2 = (weights p l m).1 := by
  have he := width_zero h p m
  unfold width at he
  omega

lemma max_corner (p m : ℕ) (l : List ℕ) :
    (m+p*l.sum).choose 2 ≤ (weights p l m).1 := by
  induction l generalizing m with
  | nil => simp [weights]
  | cons u l ih =>
    rw [List.sum_cons,mul_add,← add_assoc,weights]
    exact (ih _).trans (Nat.le_add_right _ _)

lemma sum_lower (h : l.prod ≠ 0) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.prod_cons,mul_ne_zero_iff] at h
    have := ih h.2
    rw [List.length_cons,List.sum_cons]
    omega

lemma space [hp : Fact p.Prime] (hl : 3 ≤ l.length) (h : l.prod ≠ 0) (m : ℕ) :
    2*p ≤ (weights p l m).1 := by
  have ht := hp.out.two_le
  have hm := Nat.mul_le_mul_left p (show 2 ≤ l.sum from
    (by decide : 2 ≤ 3).trans (hl.trans (sum_lower h)))
  apply le_trans _ (max_corner p m l)
  apply le_trans _ (Nat.choose_le_choose 2 (show 2*p ≤ m+p*l.sum by omega))
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left (2*p) (show 2 ≤ 2*p-1 by omega)
  omega

def Top (f : ℤ[X]) (n : ℕ) (g : ℤ[X]) :=
  f.natDegree ≤ n ∧ reflect n f=g ∧ X ∣ g-1

variable {f g a' b' : ℤ[X]}

lemma Top.mul (h₁ : Top f m a') (h₂ : Top g n b') : Top (f*g) (m+n) (a'*b') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h₁.1 h₂.1),?_,?_⟩
  · rw [reflect_mul _ _ h₁.1 h₂.1,h₁.2.1,h₂.2.1]
  · rw [show a'*b'-1=(a'-1)*b'+(b'-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h₁.2.2 _) h₂.2.2

lemma Top.degree (h : Top f n a') : f.natDegree=n := by
  have he := X_dvd_iff.mp h.2.2
  rw [← h.2.1,coeff_sub,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,
    coeff_one_zero,sub_eq_zero] at he
  exact natDegree_eq_of_le_of_coeff_ne_zero h.1 (by rw [he];exact one_ne_zero)

lemma faces (p m : ℕ) (l : List ℕ) :
    Top (grid p circuitPolyStar l m).1 (weights p l m).1 (grid p P l m).1 ∧
    Top (grid p circuitPolyStar l m).2 (weights p l m).2 (grid p P l m).2 := by
  induction l generalizing m with
  | nil =>
    exact ⟨⟨bounded m,rfl,head_one _⟩,⟨by simp [grid,weights],by simp [grid,weights,reflect_one],
      by simp [grid]⟩⟩
  | cons u l ih =>
    exact ⟨(ih (m+p*u)).1.mul (ih m).2,(ih (m+p*u)).2.mul (ih m).1⟩

end Cube

