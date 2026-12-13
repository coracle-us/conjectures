import Join

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


structure Sig where
  s : ℝ
  p : ℝ
  q : ℝ
  i : ℝ
  w : ℝ

def Sig.mul (X Y : Sig) : Sig :=
  ⟨X.s*Y.p+X.q*Y.s,X.p*Y.p+X.i*Y.s,X.q*Y.q+X.s*Y.i,
    X.p*Y.i+X.i*Y.q,X.w*Y.w⟩

def Sig.rev (X : Sig) : Sig := ⟨X.s,X.q,X.p,X.i,X.w⟩
def Sig.x (X : Sig) := Real.sqrt (X.p*X.q)
def Sig.t (X : Sig) := Real.sqrt (X.i*X.s)

namespace Pair
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  [Fintype α] [Fintype β] {d : Pair α} {l : Pair β}

def stats (d : Pair α) : Sig := ⟨d.S.card,d.P.card,d.Q.card,d.I.card,d.W.card⟩

lemma stats_rev (d : Pair α) : d.flip.stats = d.stats.rev := by
  simp only [stats,Sig.rev,W,flip_S,flip_P,flip_Q,flip_I,inter_comm d.P d.Q]

lemma card_prodset {X : Finset (Finset (α ⊕ β))} {Y : Finset (Finset α × Finset β)}
    (h : ∀ U, U ∈ X ↔ (U.toLeft,U.toRight) ∈ Y) : X.card = Y.card := by
  apply card_bij (fun U _ => (U.toLeft,U.toRight))
  · exact fun a ha => (h a).mp ha
  · intro a _ b _ he
    exact sumEquiv.injective he
  rintro ⟨a,b⟩ hb
  exact ⟨a.disjSum b,(h _).mpr (by simpa using hb),by simp⟩

lemma card_blocks {X : Finset (Finset (α ⊕ β))} {A C : Finset (Finset α)}
    {B D : Finset (Finset β)}
    (h : ∀ U, U ∈ X ↔ (U.toLeft ∈ A ∧ U.toRight ∈ B) ∨
      (U.toLeft ∈ C ∧ U.toRight ∈ D))
    (h' : ∀ U, U ∈ A → U ∈ C → False) :
    (X.card:ℝ) = A.card*(B.card:ℝ)+C.card*(D.card:ℝ) := by
  have hd : Disjoint (A ×ˢ B) (C ×ˢ D) := disjoint_left.mpr (fun _ h1 h2 =>
    h' _ (mem_product.mp h1).1 (mem_product.mp h2).1)
  have e : X.card = ((A ×ˢ B) ∪ (C ×ˢ D)).card :=
    card_prodset (by simp only [h,mem_union,mem_product,implies_true])
  rw [e,card_union_of_disjoint hd,card_product,card_product]
  push_cast
  rfl

lemma stats_mul (hd : d.Rich) (hl : l.Rich) :
    (link hd hl).stats = d.stats.mul l.stats := by
  have h1 := card_blocks (link_S hd hl) (fun _ h k => by have := qs k h; omega)
  have h2 := card_blocks (link_P hd hl) (fun _ h k => by have := ip k h; omega)
  have h3 := card_blocks (link_Q hd hl) (fun _ h k => by have := qs h k; omega)
  have h4 := card_blocks (link_I hd hl) (fun _ h k => by have := ip k h; omega)
  have h5 : (link hd hl).W.card = (d.W ×ˢ l.W).card :=
    card_prodset (by simp only [link_W,mem_product,implies_true])
  rw [card_product] at h5
  simp only [Sig.mul,stats,h1,h2,h3,h4,h5,Nat.cast_mul]

lemma rich_link (hd : d.Rich) (hl : l.Rich) : (link hd hl).Rich := by
  obtain ⟨x,hx⟩ := hd.hp
  obtain ⟨y,hy⟩ := hl.hi
  obtain ⟨u,hu⟩ := hd.hs
  obtain ⟨v,hv⟩ := hl.hp
  exact ⟨⟨x.disjSum y,(link_I hd hl _).mpr (.inl (by simp only [toLeft_disjSum,
    toRight_disjSum,hx,hy,and_self]))⟩, ⟨u.disjSum v,(link_S hd hl _).mpr (.inl
      (by simp only [toLeft_disjSum,toRight_disjSum,hu,hv,and_self]))⟩⟩

end Pair


namespace Sig
universe u
variable {α : Type u} {X Y : Sig}

structure Good (X : Sig) : Prop where
  hs : 0 < X.s
  hp : 0 < X.p
  hq : 0 < X.q
  hi : 0 < X.i
  hw : 0 ≤ X.w

lemma Good.hx (h : X.Good) : 0 < X.x := Real.sqrt_pos.mpr (mul_pos h.hp h.hq)
lemma Good.ht (h : X.Good) : 0 < X.t := Real.sqrt_pos.mpr (mul_pos h.hi h.hs)
lemma Good.xsq (h : X.Good) : X.x^2 = X.p*X.q := Real.sq_sqrt (mul_pos h.hp h.hq).le
lemma Good.tsq (h : X.Good) : X.t^2 = X.i*X.s := Real.sq_sqrt (mul_pos h.hi h.hs).le

/-- Any finite marked matroid at this universe, with all four cells nonempty. -/
def Model (_ : Type u) (X : Sig) : Prop :=
  ∃ (β : Type u) (_ : DecidableEq β) (_ : Fintype β) (d : Pair β),
    d.Rich ∧ X = d.stats

lemma Model.of_pair [DecidableEq α] [Fintype α] {d : Pair α} (h : d.Rich) :
    Model α d.stats := ⟨_,_,_,_,h,rfl⟩

lemma Model.good (h : Model α X) : Good X := by
  obtain ⟨β,_,_,d,hd,rfl⟩ := h
  constructor
  · exact Nat.cast_pos.mpr hd.hs.card_pos
  · exact Nat.cast_pos.mpr hd.hp.card_pos
  · exact Nat.cast_pos.mpr hd.hq.card_pos
  · exact Nat.cast_pos.mpr hd.hi.card_pos
  · exact Nat.cast_nonneg _

lemma Model.rev (h : Model α X) : Model α X.rev := by
  obtain ⟨β,_,_,d,hd,rfl⟩ := h
  exact ⟨β,_,_,_,hd.rev,(Pair.stats_rev _).symm⟩

lemma Model.mul (h : Model α X) (h' : Model α Y) : Model α (X.mul Y) := by
  obtain ⟨β,_,_,d,hd,rfl⟩ := h
  obtain ⟨γ,_,_,l,hl,rfl⟩ := h'
  exact ⟨β ⊕ γ,_,_,_,Pair.rich_link hd hl,(Pair.stats_mul hd hl).symm⟩

lemma Model.with_small (h : Model α X) (h' : Model Unit Y) : Model α (X.mul Y) := by
  obtain ⟨β,_,_,d,hd,rfl⟩ := h
  obtain ⟨γ,_,_,l,hl,rfl⟩ := h'
  exact ⟨β ⊕ γ,_,_,_,Pair.rich_link hd hl,(Pair.stats_mul hd hl).symm⟩

lemma Model.pos_side (h : Model α X) : X.t ≤ X.x + X.w := by
  obtain ⟨β,_,_,d,hd,rfl⟩ := h
  exact d.overlap_pos hd.hi hd.hs
end Sig

end Corr
