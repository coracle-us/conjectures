import Summit.Base
/-! The low displacement determines the short vertex in the quotient. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type}

def pair (M : Type) : Families p A → (A ⊕ M) × (A ⊕ M)
  | .inl (_,i) => (.inl i.1.1,.inl i.1.2)
  | .inr (_,i) => (.inl i,.inl i)

def other (σ : Perm M) (a : A × M → Big p) :
    Aux p A M → (A ⊕ M) × (A ⊕ M)
  | .inl (_,i) => (.inl i,.inl i)
  | .inr (.inl (i,x)) => (.inl i,.inr ((roll σ (a (i,x))).symm x))
  | .inr (.inr (i,x)) => (.inr x,.inl i)

def endsOf (σ : Perm M) (a : A × M → Big p) : Base p A M → (A ⊕ M) × (A ⊕ M) :=
  ends p (pair M) (other σ a)

def first : Families p A → Big p
  | .inl (u,_) => rep u
  | .inr (v,_) => rep v.val

def residual (a : A × M → ZMod (H p)) : Aux p A M → Big p
  | .inl (d,_) => up p d.val
  | .inr (.inl i) => rep (a i)
  | .inr (.inr _) => 0

def steps : Forms p (Aux p A M) (A × M)
  | .inr (.inl w) => LinearMap.proj w
  | _ => 0

def disps (a : A × M → Big p) : Base p A M → Big p
  | .inl (u,i) => first i + up p u
  | .inr (.inl (d,_)) => up p d.val
  | .inr (.inr (.inl i)) => a i
  | .inr (.inr (.inr _)) => 0

def lift (σ : Perm M) (u : Big p) : A ⊕ M → Board p A M
  | .inl i => .inl (u,i)
  | .inr x => .inr (roll σ u x)

omit hp in
lemma lift_inj (σ : Perm M) (u : Big p) : Function.Injective (lift (A:=A) σ u) := by
  rintro (i|x) (j|y) h <;> simp [lift] at h ⊢ <;> assumption

def recover (d : Base p A M → Big p) (i : A × M) : Big p :=
  d (.inr (.inr (.inl i)))

omit hp in
lemma recover_disps (a : A × M → Big p) : recover (disps a) = a := rfl

lemma tail_point (σ : Perm M) (u : Big p) (q : Base p A M) (a : A × M → Big p) :
    (pointRaw σ (.inl (u,raw q))).val.1 = lift σ u (endsOf σ a q).1 := by
  rcases q with ⟨d,(⟨v,i⟩|⟨v,i⟩)⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩) <;> rfl

lemma head_point {σ : Perm M} (hs : σ^(H p)=1) (u : Big p) (q : Base p A M)
    (a : A × M → Big p) :
    (pointRaw σ (.inl (u,raw q))).val.2 =
      lift σ (u+disps a q) (endsOf σ a q).2 := by
  rcases q with ⟨d,(⟨v,i⟩|⟨v,i⟩)⟩|⟨d,i⟩|(⟨i,w⟩|⟨i,w⟩)
  · rfl
  · rfl
  · rfl
  · change Sum.inr _ = Sum.inr _
    simp [disps,roll_add hs]
  · simp [pointRaw,raw,lift,disps,endsOf,ends,other]

end Summit
