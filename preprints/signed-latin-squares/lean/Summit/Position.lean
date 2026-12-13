import Summit.Roll
/-! Arc positions, including the short endpoints. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type}
def pointRaw (σ : Perm M) : Rotation.Layer (H p*p) A M → Arc (Space (H p*p) A M)
  | .inl (u,.inl (d,i)) => ⟨(.inl (u,i.val.1),.inl (u+d,i.val.2)),by
      intro h
      exact i.property (Prod.mk.inj (Sum.inl.inj h)).2⟩
  | .inl (u,.inr (.inl (d,i))) => ⟨(.inl (u,i),.inl (u+d.val,i)),by
      intro h
      have := (Prod.mk.inj (Sum.inl.inj h)).1
      exact d.property (add_eq_left.mp this.symm)⟩
  | .inl (u,.inr (.inr (.inl (i,w)))) => ⟨(.inl (u,i),.inr (roll σ u w)),by simp⟩
  | .inl (u,.inr (.inr (.inr (i,w)))) => ⟨(.inr (roll σ u w),.inl (u,i)),by simp⟩
  | .inr i => ⟨(.inr i.val.1,.inr i.val.2),fun h => i.property (Sum.inr.inj h)⟩

def decodeRaw (σ : Perm M) [DecidableEq A] (x : Arc (Space (H p*p) A M)) : Rotation.Layer (H p*p) A M := by
  rcases x with ⟨⟨⟨u,i⟩|w,⟨v,j⟩|z⟩,hne⟩
  · by_cases h : i = j
    · exact .inl (u,.inr (.inl (⟨v-u, fun e =>
        hne (congrArg Sum.inl (Prod.ext (sub_eq_zero.mp e).symm h))⟩,i)))
    · exact .inl (u,.inl (v-u,⟨(i,j),h⟩))
  · exact .inl (u,.inr (.inr (.inl (i,(roll σ u).symm z))))
  · exact .inl (v,.inr (.inr (.inr (j,(roll σ v).symm w))))
  · exact .inr ⟨(w,z),fun h => hne (congrArg Sum.inr h)⟩

def pointsRaw (σ : Perm M) [DecidableEq A] :
    Rotation.Layer (H p*p) A M ≃ Arc (Space (H p*p) A M) where
  toFun := pointRaw σ
  invFun := decodeRaw σ
  left_inv x := by
    rcases x with ⟨u,(⟨d,⟨⟨i,j⟩,(h : i ≠ j)⟩⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩))⟩|⟨⟨w,z⟩,h⟩
    · simp [pointRaw,decodeRaw,h]
    · simp [pointRaw,decodeRaw]
    · simp [pointRaw,decodeRaw]
    · simp [pointRaw,decodeRaw]
    · rfl
  right_inv x := by
    rcases x with ⟨⟨⟨u,i⟩|w,⟨v,j⟩|z⟩,hne⟩
    · by_cases h : i = j
      · subst j
        simp [decodeRaw,pointRaw]
      · simp [decodeRaw,pointRaw,h]
    · simp [pointRaw,decodeRaw]
    · simp [pointRaw,decodeRaw]
    · rfl

lemma arc_spin_raw {σ : Perm M} (hs : σ^(H p)=1) [DecidableEq A] (x : Rotation.Layer (H p*p) A M) :
    arcs (turn (H p*p) A σ) (pointsRaw σ x) =
      pointsRaw σ (turn (H p*p) (Rotation.Base (H p*p) A M) (arcs σ) x) := by
  rcases x with ⟨u,(⟨d,i⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩))⟩|r <;>
    apply Subtype.ext <;> simp [pointsRaw,arcs,pointRaw,add_right_comm,show ∀ u : Big p, roll σ (u+1)=σ * roll σ u from fun u => by rw [add_comm,roll_add hs,roll_one hs]]


end Summit
