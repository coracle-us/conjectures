import Tilt.Sharp
import Tilt.ContentQuestion
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


abbrev Both (I : Type) := Option (Option I)

def pair (i j : Fin 2) (x : Bin I) : Bin (Both I)
  | none => i
  | some none => j
  | some (some z) => x z

def delta (F : Bin (Both I) → ℤ) (x : Bin I) : ℤ :=
  F (pair 0 1 x) - F (pair 1 0 x)

omit [Fintype I] [DecidableEq I] in
lemma delta_onto (G : Bin I → ℤ) : ∃ F, delta F = G := by
  refine ⟨fun y => if y none = 0 then G (fun i => y (some (some i))) else 0,?_⟩
  funext x
  simp [delta,pair]

lemma sum_pair (F : Bin (Both I) → ℤ) :
    ∑ y, F y = ∑ x : Bin I, (F (pair 0 0 x) + F (pair 0 1 x) +
                              (F (pair 1 0 x) + F (pair 1 1 x))) := by
  let e : (Fin 2 × (Fin 2 × Bin I)) ≃ Bin (Both I) :=
    { toFun := fun c => pair c.1 c.2.1 c.2.2
      invFun := fun y => (y none,y (some none),fun i => y (some (some i)))
      left_inv := by intro c; rfl
      right_inv := by
        intro y
        funext i
        rcases i with _ | (_|i) <;> rfl }
  rw [← e.sum_comp F]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,sum_add_distrib]
  rw [add_add_add_comm]
  rfl

omit [DecidableEq I] in
lemma pair_count (i j : Fin 2) (y : Bin I) :
    #(fiber (pair i j y) 1) = (if i=1 then 1 else 0) +
      ((if j=1 then 1 else 0) + #(fiber y 1)) := by
  unfold fiber
  rw [card_filter,card_filter,Fintype.sum_option,Fintype.sum_option]
  rfl

omit [Fintype I] [DecidableEq I] in
lemma pair_align (i j k l : Fin 2) (x y : Bin I) :
    align (pair i j x) (pair k l y) ↔
    (i.val=0 ∨ i.val=k.val+1) ∧ (j.val=0 ∨ j.val=l.val+1) ∧ align x y := by
  constructor
  · intro h
    exact ⟨h none,h (some none),fun s => h (some (some s))⟩
  · rintro ⟨hi,hj,h⟩ s
    rcases s with _|(_|s)
    · exact hi
    · exact hj
    · exact h s

lemma delta_move (F : Bin (Both I) → ℤ) :
    delta (move (r+1) F) = move r (delta F) := by
  funext x
  unfold delta move
  rw [sum_pair,sum_pair,←mul_sub,←sum_sub_distrib,pow_succ,mul_assoc,neg_one_mul,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  simp only [any,pair_count,pair_align]
  simp [show (1:ℕ)+#(fiber y 1) = #(fiber y 1)+1 from add_comm _ _]
  by_cases h : #(fiber y 1)=r ∧ align x y <;> simp [h]

lemma delta_walk (F : Bin (Both I) → ℤ) :
    delta (walk (r+1) F m) = walk r (delta F) m := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [walk,delta_move,ih,walk]
end Tilt.Kneser
