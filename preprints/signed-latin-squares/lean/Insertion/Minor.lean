import Insertion.Falling
/-! Alternation makes a leading minor shift the operator parameter. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Insertion
open MvPolynomial Finset Equiv Matrix
open scoped Nat
variable {R S : Type} [CommRing R] [CommRing S] {m n k p : ℕ}
open Ladder (Mat RingX Cell vars)

variable {A : Type} [Fintype A] [DecidableEq A]

lemma change_entry (v : Cell m) (u w : A → Fin m) (σ : Perm A) (b : A) :
    join R v (X (u (σ b),w b)) * (∏ i ∈ univ.erase b, X (u (σ i),w i)) =
    X (v.1,w b) * ∏ i, X (u (σ i),Function.update w b v.2 i) := by
  rw [join_X,← mul_prod_erase _ (fun i => X (u (σ i),Function.update w b v.2 i))
    (mem_univ b),Function.update_self]
  have h : (∏ i ∈ univ.erase b, X (u (σ i),Function.update w b v.2 i) : RingX m R) =
      ∏ i ∈ univ.erase b, X (u (σ i),w i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [h]
  simp only
  ring

lemma join_box (v : Cell m) (u w : A → Fin m) :
    join R v (box R u w) =
      ∑ b, X (v.1,w b) * box R u (Function.update w b v.2) := by
  simp only [box_sum,map_sum,join_mul,join_C,mul_zero,add_zero,join_prod,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun σ _ => ?_
  rw [change_entry]
  ring

lemma join_column (v : Cell m) (u w : A → Fin m) (b : A) (he : w b = v.2) :
    join R v (box R u w) = X v * box R u w := by
  rw [join_box,sum_eq_single b]
  · rw [← he,Function.update_eq_self,he]
  · intro c _ hc
    apply mul_eq_zero_of_right
    rw [box]
    apply Matrix.det_zero_of_column_eq hc
    intro i
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,Function.update_self,
      Function.update_of_ne (Ne.symm hc),he]
  · simp

def Pass (H P : RingX m R) := ∀ (T : R) (f : RingX m R),
  applyOp T P (H*f) = H * applyOp (T+1) P f

variable {H P Q : RingX m R}

lemma Pass.const (H : RingX m R) (a : R) : Pass H (C a) := by
  intro T f
  rw [op_C,op_C,mul_left_comm]
lemma Pass.one (H : RingX m R) : Pass H 1 := by
  simpa using Pass.const H 1
lemma Pass.add (hp : Pass H P) (hq : Pass H Q) : Pass H (P+Q) := by
  intro T f
  simp only [map_add,LinearMap.add_apply,hp T,hq T,mul_add]
lemma Pass.mul (hp : Pass H P) (hq : Pass H Q) : Pass H (P*Q) := by
  intro T f
  rw [map_mul (applyOp T),map_mul (applyOp (T+1)),Module.End.mul_apply,Module.End.mul_apply,hq T,hp T]

lemma Pass.cells (v : Cell m) (he : join R v H=X v*H) : Pass H (X v) := by
  intro T f
  rw [op_X,op_X,push_apply,push_apply,join_mul,he,map_add,map_one]
  ring

lemma Pass.prod {B : Type} (s : Finset B) (f : B → RingX m R)
    (h : ∀ b ∈ s, Pass H (f b)) : Pass H (∏ b ∈ s, f b) :=
  prod_induction _ (Pass H) (fun _ _ => Pass.mul) (Pass.one H) h

lemma Pass.pow (hp : Pass H P) (n : ℕ) : Pass H (P^n) := by
  induction n with
  | zero => simpa using Pass.one H
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma Pass.minor (u w : A → Fin m)
    (h : ∀ i j, join R (u i,w j) H=X (u i,w j)*H) : Pass H (box R u w) := by
  rw [box_sum]
  have h0 : Pass H 0 := by simpa using Pass.const H 0
  refine sum_induction _ (Pass H) (fun _ _ => Pass.add) h0 ?_
  intro σ _
  exact (Pass.const _ _).mul (Pass.prod _ _ (fun i _ => Pass.cells _ (h _ _)))

end Insertion
