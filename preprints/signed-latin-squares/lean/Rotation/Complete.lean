import Rotation.Route
/-!
# The circuit polynomial and fixed routings of a loopless complete digraph
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Finset Equiv AlonTarsiOrders Polynomial

abbrev Arc (V : Type) := {x : V × V // x.1 ≠ x.2}

variable {V W : Type}

def arcs (e : V ≃ W) : Arc V ≃ Arc W where
  toFun x := ⟨(e x.1.1,e x.1.2),fun h => x.2 (e.injective h)⟩
  invFun x := ⟨(e.symm x.1.1,e.symm x.1.2),fun h => x.2 (e.symm.injective h)⟩
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma arcs_apply (e : V ≃ W) (x : Arc V) : (arcs e x).1 = (e x.1.1,e x.1.2) := rfl

lemma arcs_mul (e f : Perm V) : arcs (e*f) = arcs e * arcs f := rfl

@[simp] lemma arcs_one : arcs (1:Perm V) = 1 := by
  ext x <;> rfl

variable [Fintype V] [DecidableEq V]

lemma arc_card (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card (Arc V) = Fintype.card V * (Fintype.card V - 1) := by
  let e : {x : V × V // x.1 = x.2} ≃ V := {
    toFun := fun x => x.1.1
    invFun := fun i => ⟨(i,i),rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl x.2)
    right_inv := fun _ => rfl }
  have h := Fintype.card_subtype_compl (fun x : V × V => x.1 = x.2)
  rw [Fintype.card_congr e, Fintype.card_prod,← Nat.mul_one (Fintype.card V)] at h
  simpa [Nat.mul_sub] using h

abbrev valid (T : Perm (Arc V)) := routes (V:=V) (fun x : Arc V => x.val) T

open Classical in
def term (T : Perm (Arc V)) : ℤ[X] := if valid T then X^numCycles T else 0

def poly (V : Type) [Fintype V] [DecidableEq V] : ℤ[X] :=
  ∑ T : Perm (Arc V), term T

open Classical in
def fixed (P : Perm V) : ℤ[X] :=
  ∑ T : Perm (Arc V), if Commute (arcs P) T then term T else 0

variable [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma term_congr (e : V ≃ W) (T : Perm (Arc V)) :
    term ((arcs e).permCongr T) = term T := by
  classical
  have h : valid ((arcs e).permCongr T) ↔ valid T := by
    rw [valid, routes_congr]
    simp [valid,routes]
  exact if_congr h (congrArg (fun x => X ^ x) (numCycles_permCongr _ _)) rfl

lemma poly_congr (e : V ≃ W) : poly W = poly V := by
  unfold poly
  rw [← Equiv.sum_comp (arcs e).permCongr]
  exact sum_congr rfl fun i _ => term_congr e i

lemma fixed_congr (e : V ≃ W) (P : Perm V) (Q : Perm W) (h : ∀ v, Q (e v) = e (P v)) :
    fixed Q = fixed P := by
  classical
  have he : arcs Q = (arcs e).permCongr (arcs P) := by
    ext a : 1
    obtain ⟨x,rfl⟩ := (arcs e).surjective a
    apply Subtype.ext
    simp [h]
  unfold fixed
  rw [← Equiv.sum_comp (arcs e).permCongr]
  refine sum_congr rfl fun T _ => ?_
  have hc : Commute (arcs Q) ((arcs e).permCongr T) ↔ Commute (arcs P) T := by
    rw [he,Commute,Commute,SemiconjBy,SemiconjBy,← permCongr_mul,← permCongr_mul,
      (arcs e).permCongr.injective.eq_iff]
  exact if_congr hc (term_congr e T) rfl

lemma poly_fin (n : ℕ) : poly (Fin n) = circuitPolyStar n := by
  classical
  unfold poly circuitPolyStar Multidigraph.circuitPoly Multidigraph.transitionSystems
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  have h : valid T ↔ (completeStar n).IsTransitionSystem T := by
    unfold valid routes Multidigraph.IsTransitionSystem
    exact forall_congr' fun x => eq_comm
  exact if_congr h rfl rfl

end Rotation
