import Connected.Lucas
import Connected.Orbit
/-! The types on a complete graph with several disjoint moving blocks and m fixed vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Connected
open Finset
open Equiv Polynomial AlonTarsiOrders
open Rotation (Arc Space move)
variable {p : ℕ} {m : ℕ}
variable {A : Type} [DecidableEq A] {G H : Pile A}

abbrev Point (p m : ℕ) (A : Type) := Space p A (Fin m)

def tag : Point p m A → Finset A
  | .inl (_,i) => {i}
  | .inr _ => ∅

def colour (p m : ℕ) (A : Type) [DecidableEq A] (x : Arc (Point p m A)) :=
  tag x.val.1 ∪ tag x.val.2

abbrev Wire (p m : ℕ) (G : Pile A) := Edges (colour p m A) G
abbrev ends (p m : ℕ) (A : Type) (x : Arc (Point p m A)) := x.val
abbrev Route (p m : ℕ) (G : Pile A) := Perm (Wire p m G)
abbrev legal (π : Route p m G) := Valid (colour p m A) (ends p m A) G π
abbrev joined (π : Route p m G) := Whole (colour p m A) G π

omit [DecidableEq A] in
lemma tag_card (x : Point p m A) : #(tag x) ≤ 1 := by
  rcases x with ⟨_,_⟩|_ <;> simp [tag]

lemma colour_card (x : Arc (Point p m A)) : #(colour p m A x) ≤ 2 :=
  (card_union_le ..).trans (Nat.add_le_add (tag_card _) (tag_card _))

def embed (S : Finset A) : Point p m S → Point p m A :=
  fun y => Sum.map (Prod.map id Subtype.val) id y

omit [DecidableEq A] in
lemma embed_inj (S : Finset A) : Function.Injective (embed (p:=p) (m:=m) S) := by
  rintro (⟨x,i⟩|u) (⟨y,j⟩|v) h <;> simp [embed] at h ⊢
  all_goals exact h

omit [DecidableEq A] in
lemma embed_image (S : Finset A) (x : Point p m A) (h : tag x ⊆ S) :
    ∃ y, embed S y = x := by
  rcases x with ⟨u,i⟩|j
  · exact ⟨.inl (u,⟨i,h (mem_singleton_self _)⟩),rfl⟩
  · exact ⟨.inr j,rfl⟩

omit [DecidableEq A] in
lemma tag_embed (S : Finset A) (x : Point p m S) : tag (embed S x) ⊆ S := by
  rcases x with ⟨u,i⟩|j <;> simp [embed,tag]

variable [Fintype A]

def wires (p m : ℕ) (S : Finset A) :
    Arc (Point p m S) ≃ Wire p m (present (types A) S) :=
  Equiv.ofBijective (fun x =>
    let y : Arc (Point p m A) :=
      ⟨(embed S x.val.1,embed S x.val.2),fun e => x.property (embed_inj S e)⟩
    ⟨y,mem_filter.mpr ⟨mem_types.mpr (colour_card y),union_subset (tag_embed S _) (tag_embed S _)⟩⟩)
    (by
      constructor
      · intro x y h
        have e := congrArg (fun z : Wire p m (present (types A) S) => z.val.val) h
        exact Subtype.ext (Prod.ext (embed_inj S (congrArg Prod.fst e))
          (embed_inj S (congrArg Prod.snd e)))
      · rintro ⟨⟨⟨i,j⟩,hne⟩,ht⟩
        obtain ⟨hi,hj⟩ := union_subset_iff.mp (mem_filter.mp ht).2
        obtain ⟨u,rfl⟩ := embed_image S i hi
        obtain ⟨v,rfl⟩ := embed_image S j hj
        exact ⟨⟨(u,v),fun he => hne (congrArg (embed S) he)⟩,rfl⟩)

abbrev graph (p m : ℕ) [Fact p.Prime] (G : Pile A) :=
  total (colour p m A) (ends p m A) G

abbrev part (p m : ℕ) [Fact p.Prime] (G : Pile A) :=
  atom (colour p m A) (ends p m A) G

lemma evaluate (p m : ℕ) [Fact p.Prime] (S : Finset A) :
    onSet (graph p m) (types A) S = circuitPolyStar (p*#S+m) := by
  classical
  rw [← Terraces.poly_card (Point p m S) _ (by simp [Point,Space,ZMod.card])]
  unfold onSet graph total Rotation.poly
  rw [← Equiv.sum_comp (wires p m S).permCongr]
  apply sum_congr rfl
  intro π _
  have he : legal ((wires p m S).permCongr π) ↔ Rotation.valid π := by
    unfold legal Valid
    rw [Rotation.routes_congr]
    exact forall_congr' fun i => (embed_inj S).eq_iff
  exact if_congr he (congrArg (fun n => (X:ℤ[X])^n) (numCycles_permCongr ..)) rfl

end Connected
