import Rotation.Coordinates
/-!
# Compatibility of a lifted permutation with the transitions
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Equiv Finset Polynomial AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime] {A M : Type}

def lift (u : ZMod p) : A ⊕ M → Space p A M
  | .inl i => .inl (u,i)
  | .inr w => .inr w

def forget (p : ℕ) : Space p A M → A ⊕ M
  | .inl (_,i) => .inl i
  | .inr w => .inr w

def recover (d : Base p A M → ZMod p) (i : A × M) : ZMod p :=
  d (.inr (.inr (.inl i)))

lemma recover_disps (a : A × M → ZMod p) : recover (disps a) = a := by
  funext i
  simp [disps,recover,volts,step,choice]

lemma tail_point (u : ZMod p) (q : Base p A M) :
    (point (.inl (u,q))).val.1 = lift u (quotientEnds p A M q).1 := by
  rcases q with ⟨d,i⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩) <;> rfl

lemma head_point (u : ZMod p) (q : Base p A M) (a : A × M → ZMod p) :
    (point (.inl (u,q))).val.2 = lift (u+disps a q) (quotientEnds p A M q).2 := by
  rcases q with ⟨d,i⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩)
  · rfl
  · simp [point,lift,disps,volts,step,choice,quotientEnds,ends,remaining]
  · rfl
  · simp [point,lift,disps,volts,step,choice,quotientEnds,ends,remaining]

lemma spec (d : Base p A M → ZMod p) (π : Perm (Base p A M))
    (h : ∀ u q, (point (.inl (u,q))).val.2 =
                     (point (.inl (u+d q,π q))).val.1) :
    routes (quotientEnds p A M) π ∧ d = disps (recover d) := by
  have eq (q : Base p A M) :
      lift (disps (recover d) q) (quotientEnds p A M q).2 =
      lift (d q) (quotientEnds p A M (π q)).1 := by
    simpa only [head_point (a:=recover d),tail_point,zero_add] using h 0 q
  have he : routes (quotientEnds p A M) π := by
    intro q
    have drop (u : ZMod p) (v : A ⊕ M) : forget p (lift u v) = v := by cases v <;> rfl
    simpa only [drop] using congrArg (forget p) (eq q)
  refine ⟨he,funext ?_⟩
  intro q
  have e := eq q
  rw [← he q] at e
  rcases q with ⟨t,i⟩|⟨t,i⟩|(⟨i,w⟩|⟨i,w⟩)
  · exact (Prod.mk.inj (Sum.inl.inj e)).1.symm
  · exact (Prod.mk.inj (Sum.inl.inj e)).1.symm
  · simp [volts,step,choice,recover,disps]
  · exact (Prod.mk.inj (Sum.inl.inj e)).1.symm

variable [DecidableEq A]

theorem valid_iff (π : Perm (Base p A M)) (d : Base p A M → ZMod p) (τ : Perm (Arc M)) :
    valid ((points p A M).permCongr (encode π d τ)) ↔
    valid τ ∧ routes (quotientEnds p A M) π ∧ d = disps (recover d) := by
  rw [valid,routes_congr]
  constructor
  · intro h
    refine ⟨?_,spec d π (fun u q => h (.inl (u,q)))⟩
    intro i
    exact Sum.inr.inj (h (.inr i))
  · rintro ⟨ht,hp,he⟩ (⟨u,q⟩|i)
    · change (point (.inl (u,q))).val.2 = (point (.inl (u+d q,π q))).val.1
      rw [head_point (a:=recover d),tail_point,hp q,← he]
    · exact congrArg Sum.inr (ht i)

end Rotation
