import Pivot.Expand
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}

def line (D : Edges V) (i : V) := univ.filter fun j => (i,j) ∈ D
@[simp] lemma mem_line (D : Edges V) (i j : V) : j ∈ line D i ↔ (i,j) ∈ D := by simp [line]
def ok (B : Finset V) (g : Word V) := Function.Injective g ∧ ∀ k, g k ∉ B
def clear (z : V) (B : Finset V) (f : Word V) :=
  (∀ k l, f k ≠ z → f k = f l → k=l) ∧ ∀ k, f k ≠ z → f k ∉ B
def marks (z : V) (f : Word V) := univ.filter fun k => f k = z
def taken (z : V) (f : Word V) := univ.filter fun k => f k ≠ z
def avail (z : V) (B : Finset V) (f : Word V) := (B ∪ (taken z f).image f)ᶜ

omit [Fintype V] in
@[simp] lemma mem_marks (z : V) (f : Word V) (k : K) : k ∈ marks z f ↔ f k = z := by
  simp [marks]
omit [Fintype V] in
@[simp] lemma mem_taken (z : V) (f : Word V) (k : K) : k ∈ taken z f ↔ f k ≠ z := by
  simp [taken]
@[simp] lemma mem_avail (z : V) (B : Finset V) (f : Word V) (x : V) :
   x ∈ avail z B f ↔ x ∉ B ∧ (∀ k, f k ≠ z → f k ≠ x) := by
  simp [avail]

variable {B : Finset V} {f g : Word V} {z : V}
omit [Fintype V] [DecidableEq V] in
lemma is_clear (h : ok B g) (e : allow z f g) : clear z B f := by
  refine ⟨?_,?_⟩
  · intro k l a b
    have c : f l ≠ z := b ▸ a
    exact h.1 (((e k).resolve_left a).symm.trans (b.trans ((e l).resolve_left c)))
  · intro k a
    exact ((e k).resolve_left a).symm ▸ h.2 k

omit [Fintype V] in
lemma card_taken (z : V) (f : Word V) : #(taken z f) + #(marks z f) = 4 := by
  simpa [K,taken,marks,add_comm] using card_filter_add_card_filter_not (s:=(univ : Finset K)) (fun k => f k = z)

lemma card_avail (h : clear z B f) :
   #(avail z B f) = Fintype.card V - (#B + #(taken z f)) := by
  have hi : Set.InjOn f (taken z f) := fun i a j _ e => h.1 i j ((mem_taken ..).mp a) e
  have hd : Disjoint B ((taken z f).image f) := by
    rw [disjoint_left]
    intro x hx he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact h.2 k ((mem_taken ..).mp hk) hx
  rw [avail,card_compl,card_union_of_disjoint hd,card_image_of_injOn hi]

abbrev Completion (z : V) (B : Finset V) (f : Word V) :=
  {g : Word V // ok B g ∧ allow z f g}

def fill (h : clear z B f) (x : ↥(marks z f) ↪ ↥(avail z B f)) : Completion z B f := by
  refine ⟨fun k => if hk : k ∈ marks z f then x ⟨k,hk⟩ else f k,⟨?_,?_⟩,?_⟩
  · intro k l e
    dsimp only at e
    split_ifs at e with a b b
    · exact congrArg Subtype.val (x.injective (Subtype.ext e))
    · exact absurd e.symm ((mem_avail ..).mp (x ⟨k,a⟩).2 |>.2 l (by simpa using b))
    · exact absurd e ((mem_avail ..).mp (x ⟨l,b⟩).2 |>.2 k (by simpa using a))
    · exact h.1 k l (by simpa using a) e
  · intro k
    dsimp only
    split_ifs with a
    · exact ((mem_avail ..).mp (x ⟨k,a⟩).2).1
    · exact h.2 k (by simpa using a)
  · intro k
    dsimp only
    split_ifs with a
    · exact Or.inl ((mem_marks ..).mp a)
    · exact Or.inr rfl

def read (g : Completion z B f) : ↥(marks z f) ↪ ↥(avail z B f) := by
  refine ⟨fun k => ⟨g.1 k,?_⟩,?_⟩
  · rw [mem_avail]
    refine ⟨g.2.1.2 k,?_⟩
    intro l hl e
    have a := g.2.1.1 (((g.2.2 l).resolve_left hl).symm.trans e)
    exact hl (a.symm ▸ (mem_marks ..).mp k.2)
  · intro k l e
    exact Subtype.ext (g.2.1.1 (congrArg Subtype.val e))

def bij (h : clear z B f) : Completion z B f ≃ (↥(marks z f) ↪ ↥(avail z B f)) where
  toFun := read
  invFun := fill h
  left_inv := by
    intro g
    have hg := g.2.2
    apply Subtype.ext
    funext k
    simp only [fill]
    split_ifs with a
    · rfl
    · exact (hg k).resolve_left (by simpa using a)
  right_inv := by
    intro x
    ext k
    simp [fill,read,(mem_marks ..).mp k.2]

end Pivot
