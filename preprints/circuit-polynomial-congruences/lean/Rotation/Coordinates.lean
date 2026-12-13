import Rotation.Bundles
import Rotation.Complete
/-!
# Arc coordinates under a permutation of prime order

Moving vertices have a label in A and a residue. The fixed vertices
are labelled by M. Between two moving vertices we record the change
of residue and forbid the original loops.
-/
set_option autoImplicit false
noncomputable section
namespace Rotation
open Equiv Finset Polynomial AlonTarsiOrders
variable {p : ℕ} [Fact p.Prime] {A M : Type}

abbrev Delta (p : ℕ) := {d : ZMod p // d ≠ 0}
abbrev Other (p : ℕ) (A M : Type) := (Delta p × A) ⊕ ((A × M) ⊕ (A × M))
abbrev Base (p : ℕ) (A M : Type) := Space p (Arc A) (Other p A M)
abbrev Layer (p : ℕ) (A M : Type) := Space p (Base p A M) (Arc M)

def point : Layer p A M → Arc (Space p A M)
  | .inl (u,.inl (d,i)) => ⟨(.inl (u,i.val.1),.inl (u+d,i.val.2)),by
      intro h
      exact i.property (Prod.mk.inj (Sum.inl.inj h)).2⟩
  | .inl (u,.inr (.inl (d,i))) => ⟨(.inl (u,i),.inl (u+d.val,i)),by
      intro h
      have := (Prod.mk.inj (Sum.inl.inj h)).1
      exact d.property (add_eq_left.mp this.symm)⟩
  | .inl (u,.inr (.inr (.inl (i,w)))) => ⟨(.inl (u,i),.inr w),by simp⟩
  | .inl (u,.inr (.inr (.inr (i,w)))) => ⟨(.inr w,.inl (u,i)),by simp⟩
  | .inr i => ⟨(.inr i.val.1,.inr i.val.2),fun h => i.property (Sum.inr.inj h)⟩

def decode [DecidableEq A] (x : Arc (Space p A M)) : Layer p A M := by
  rcases x with ⟨⟨⟨u,i⟩|w,⟨v,j⟩|z⟩,hne⟩
  · by_cases h : i = j
    · exact .inl (u,.inr (.inl (⟨v-u, fun e =>
        hne (congrArg Sum.inl (Prod.ext (sub_eq_zero.mp e).symm h))⟩,i)))
    · exact .inl (u,.inl (v-u,⟨(i,j),h⟩))
  · exact .inl (u,.inr (.inr (.inl (i,z))))
  · exact .inl (v,.inr (.inr (.inr (j,w))))
  · exact .inr ⟨(w,z),fun h => hne (congrArg Sum.inr h)⟩

def points (p : ℕ) [Fact p.Prime] (A M : Type) [DecidableEq A] :
    Layer p A M ≃ Arc (Space p A M) where
  toFun := point
  invFun := decode
  left_inv x := by
    rcases x with ⟨u,(⟨d,⟨⟨i,j⟩,(h : i ≠ j)⟩⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩))⟩|⟨⟨w,z⟩,h⟩
    · simp [point,decode,h]
    · simp [point,decode]
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with ⟨⟨⟨u,i⟩|w,⟨v,j⟩|z⟩,hne⟩
    · by_cases h : i = j
      · subst j
        simp [decode,point]
      · simp [decode,point,h]
    · rfl
    · rfl
    · rfl

lemma arc_spin [DecidableEq A] (x : Layer p A M) :
    arcs (spin p A M) (points p A M x) =
      points p A M (spin p (Base p A M) (Arc M) x) := by
  rcases x with ⟨u,(⟨d,i⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩))⟩|r <;>
    apply Subtype.ext <;> simp [points,arcs,point,spin,add_right_comm]

def cross (M : Type) (i : Arc A) : (A ⊕ M) × (A ⊕ M) :=
  (.inl i.1.1,.inl i.1.2)

def remaining : Other p A M → (A ⊕ M) × (A ⊕ M)
  | .inl (_,i) => (.inl i,.inl i)
  | .inr (.inl (i,w)) => (.inl i,.inr w)
  | .inr (.inr (i,w)) => (.inr w,.inl i)

def step : Other p A M → ZMod p
  | .inl (d,_) => d.val
  | .inr _ => 0

def choice : Forms p (Other p A M) (A × M)
  | .inr (.inl i) => LinearMap.proj i
  | _ => 0

abbrev quotientEnds (p : ℕ) (A M : Type) := ends p (cross (A:=A) M) (remaining (p:=p))
abbrev disps (a : A × M → ZMod p) := volts (Arc A) step choice a

end Rotation
