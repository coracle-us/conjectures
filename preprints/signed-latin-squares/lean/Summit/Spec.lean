import Summit.Ends
/-! The short-endpoint condition, with a free highest digit. -/
set_option synthInstance.maxSize 4096
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Delta Space Arc arcs encode fixed valid term Forms ends routes)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] [st : Stage p]
variable {A M : Type} {σ : Perm M}

omit hp in
lemma lift_long (σ : Perm M) {u v : Big p} (i : A) (w : A ⊕ M)
    (h : lift σ u (.inl i) = lift σ v w) : v=u := by
  cases w with
  | inl j => exact (Prod.mk.inj (Sum.inl.inj h)).1.symm
  | inr _ => exact (by contradiction)

lemma spec (hs : σ^(H p)=1) (d : Base p A M → Big p) (π : Perm (Base p A M))
    (h : ∀ u q, (pointRaw σ (.inl (u,raw q))).val.2 =
                     (pointRaw σ (.inl (u+d q,raw (π q)))).val.1) :
    routes (endsOf σ (recover d)) π ∧ d = disps (recover d) := by
  have eq (q : Base p A M) :
      lift σ (disps (recover d) q) (endsOf σ (recover d) q).2 =
      lift σ (d q) (endsOf σ (recover d) (π q)).1 := by
    simpa only [head_point hs (a:=recover d),tail_point σ (a:=recover d),zero_add] using h 0 q
  have he : d = disps (recover d) := by
    funext q
    have e := eq q
    rcases q with ⟨u,(⟨v,i⟩|⟨v,i⟩)⟩|⟨t,i⟩|(⟨i,w⟩|⟨i,w⟩)
    · exact lift_long σ i.1.2 _ e
    · exact lift_long σ i _ e
    · exact lift_long σ i _ e
    · rfl
    · exact lift_long σ i _ e
  refine ⟨?_,he⟩
  intro q
  apply lift_inj σ (d q)
  simpa only [← he] using eq q

variable [DecidableEq A]

theorem valid_iff (hs : σ^(H p)=1) (π : Perm (Base p A M)) (d : Base p A M → Big p)
    (τ : Perm (Arc M)) :
    valid ((points p A σ).permCongr (encode π d τ)) ↔
    valid τ ∧ routes (endsOf σ (recover d)) π ∧ d = disps (recover d) := by
  rw [valid,Rotation.routes_congr]
  constructor
  · intro h
    refine ⟨?_,spec hs d π (fun u q => h (.inl (u,q)))⟩
    intro i
    exact Sum.inr.inj (h (.inr i))
  · rintro ⟨ht,hr,he⟩ (⟨u,q⟩|i)
    · change (pointRaw σ (.inl (u,raw q))).val.2 =
        (pointRaw σ (.inl (u+d q,raw (π q)))).val.1
      rw [head_point hs (a:=recover d),tail_point σ (a:=recover d),hr q,← he]
    · exact congrArg Sum.inr (ht i)

end Summit
