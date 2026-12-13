import Tilt.Split
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


abbrev Front (x : Word I (a+1)) := {i : I // x i = 0}
abbrev Back (x : Word I (a+1)) := {i : I // x i ≠ 0}

def cut (x : Word I (a+1)) : Front x ⊕ Back x ≃ I := Equiv.sumCompl (fun i => x i=0)
def shift (x : Word I (a+1)) (i : Back x) : Fin a := (x i.val).pred i.property

omit [DecidableEq I] [Fintype I] in
lemma shifted (x : Word I (a+1)) (i : Back x) : (shift x i).succ = x i.val :=
  Fin.succ_pred _ _

omit [DecidableEq I] in
lemma shift_valid {x : Word I (a+1)} (h : valid t x) : valid t (shift x) := by
  intro j
  have hv := h j.succ
  rw [fiber_split (cut x),Fin.val_succ,Nat.succ_sub_succ] at hv
  have hf : fiber (fun s => x (cut x (.inl s))) j.succ = ∅ := by
    ext s
    simp [cut,s.property,Ne.symm (Fin.succ_ne_zero j)]
  have hb : fiber (fun s => x (cut x (.inr s))) j.succ = fiber (shift x) j := by
    ext s
    simp only [mem_fiber,cut,sumCompl_apply_inr,←shifted x s,Fin.succ_inj]
  rwa [hf,hb,card_empty,zero_add] at hv

omit [Fintype I] [DecidableEq I] in
lemma first_align (x : Word I (a+1)) (u : Word (Front x) (a+1)) :
    align x (join (cut x) u (shift x)) := by
  intro i
  obtain ⟨s,rfl⟩ := (cut x).surjective i
  cases s with
  | inl b => left; simp [cut,b.property]
  | inr b =>
    right
    rw [join_right,Fin.val_castSucc]
    exact (congrArg Fin.val (shifted x b)).symm

omit [Fintype I] [DecidableEq I] in
lemma first_range (x y : Word I (a+1)) (h : align x y) :
    join (cut x) (fun s => y s.val) (shift x) = y := by
  funext i
  obtain ⟨s,rfl⟩ := (cut x).surjective i
  cases s with
  | inl b => rw [join_left]; rfl
  | inr b =>
    rw [join_right]
    have ha := h b.val
    rw [←shifted x b,Fin.val_succ] at ha
    change (shift x b).castSucc = y b.val
    exact Fin.ext (Nat.succ.inj (ha.resolve_left (Nat.succ_ne_zero _)))

lemma first {x : Word I (a+1)} (hv : valid t x) (F : Word I (a+1) → ℤ) :
    trans t F x = sign (a+1) t * ∑ u ∈ univ.filter (balanced t),
      F (join (cut x) u (shift x)) := by
  unfold trans
  rw [sum_filter]
  congr 1
  symm
  refine Fintype.sum_of_injective (fun u => join (cut x) u (shift x))
    (fun _ _ h => (join_inj _ h).1) _ _ ?_ ?_
  · intro y ny
    exact ite_eq_right (fun h => ny ⟨_,first_range x y h.2⟩)
  · intro u
    simp only [follow,first_align, and_true,join_balanced _ (shift_valid hv)]

omit [DecidableEq I] in
lemma one_follow {x y : Word I 1} (hv : valid t x) : follow t x y ↔ y=x := by
  have h : y=x := Subsingleton.elim _ _
  subst y
  exact iff_of_true ⟨hv,fun s => Or.inl (by have := (x s).isLt; omega)⟩ rfl

lemma one_trans {x : Word I 1} (hv : valid t x) (F : Word I 1 → ℤ) : trans t F x = F x := by
  simp only [trans,one_follow hv,sum_ite_eq',mem_univ,ite_true]
  simp [sign]

lemma one_err {x : Word I 1} (hv : valid t x) (F : Word I 1 → ℤ) (m : ℕ) : err t F m x = 0 := by
  induction m with
  | zero => simp only [err,one_trans hv,sub_self]
  | succ _ ih => rw [err,one_trans hv,ih]
end Tilt
