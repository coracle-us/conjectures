import Summit.Position
import Summit.Bundles
/-! Splitting the long-orbit displacements into their highest digits. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type}

abbrev Families (p : ℕ) [Stage p] (A : Type) :=
  (ZMod (H p) × Arc A) ⊕ (Delta (H p) × A)
abbrev Aux (p : ℕ) (A M : Type) := (Delta p × A) ⊕ ((A × M) ⊕ (A × M))
abbrev Base (p : ℕ) [Stage p] (A M : Type) := Space p (Families p A) (Aux p A M)
abbrev Layer (p : ℕ) [Stage p] (A M : Type) := Space (H p*p) (Base p A M) (Arc M)
abbrev Board (p : ℕ) [Stage p] (A M : Type) := Space (H p*p) A M

def raw : Base p A M → Rotation.Base (H p*p) A M
  | .inl (u,.inl (v,i)) => .inl (rep v + up p u,i)
  | .inl (u,.inr (v,i)) => .inr (.inl (gap (.inl (u,v)),i))
  | .inr (.inl (d,i)) => .inr (.inl (gap (.inr d),i))
  | .inr (.inr a) => .inr (.inr a)

lemma raw_surj : Function.Surjective (raw (p:=p) (A:=A) (M:=M)) := by
  rintro (⟨z,i⟩|⟨d,i⟩|a)
  · obtain ⟨⟨v,u⟩,rfl⟩ := (join p).surjective z
    exact ⟨.inl (u,.inl (v,i)),rfl⟩
  · obtain ⟨⟨u,v⟩|d,rfl⟩ := (gap_surj (p:=p)) d
    · exact ⟨.inl (u,.inr (v,i)),rfl⟩
    · exact ⟨.inr (.inl (d,i)),rfl⟩
  · exact ⟨.inr (.inr a),rfl⟩

lemma raw_inj : Function.Injective (raw (p:=p) (A:=A) (M:=M)) := by
  rintro (⟨u,(⟨v,i⟩|⟨v,i⟩)⟩|⟨d,i⟩|a) (⟨x,(⟨y,j⟩|⟨y,j⟩)⟩|⟨e,j⟩|b) h <;>
    simp only [raw,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,
      gap_inj.eq_iff] at h ⊢ <;> try tauto
  have h1 : (v,u)=(y,x) := (join p).injective h.1
  simp only [Prod.mk.injEq] at h1
  tauto

def shape (p : ℕ) [Fact p.Prime] [Stage p] (A M : Type) :
    Base p A M ≃ Rotation.Base (H p*p) A M :=
  Equiv.ofBijective raw ⟨raw_inj,raw_surj⟩

def chart (p : ℕ) [Fact p.Prime] [Stage p] (A M : Type) :
    Layer p A M ≃ Rotation.Layer (H p*p) A M :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (shape p A M)) (Equiv.refl _)

def points (p : ℕ) [Fact p.Prime] [Stage p] (A : Type) [DecidableEq A] (σ : Perm M) :
    Layer p A M ≃ Arc (Board p A M) :=
  (chart p A M).trans (pointsRaw σ)

lemma point_left [DecidableEq A] (σ : Perm M) (u : Big p) (q : Base p A M) :
    points p A σ (.inl (u,q)) = pointRaw σ (.inl (u,raw q)) := rfl

lemma arc_turn [DecidableEq A] {σ : Perm M} (hs : σ^(H p)=1) (x : Layer p A M) :
    arcs (turn (H p*p) A σ) (points p A σ x) =
      points p A σ (turn (H p*p) (Base p A M) (arcs σ) x) := by
  rw [points,Equiv.trans_apply,arc_spin_raw hs]
  rcases x with ⟨u,q⟩|r <;> rfl

end Summit
