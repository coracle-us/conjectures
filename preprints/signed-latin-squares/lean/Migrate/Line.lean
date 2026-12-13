import Pivot.Result
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable {z j : V} {B : Finset V} {f : Word V}

/-- Insert the unavailable pivot in every ordinary row. -/
def rowTest (z : V) (D : Edges V) (i : V) (g : Word V) : ℤ :=
   if i=z then 1 else br (ok (insert z (line D i)) g)

def newX (z j : V) := ((Equiv.refl V).prodCongr (swap z j)).finsetCongr

omit [Fintype V] in
@[simp] lemma memX (D : Edges V) (i x : V) :
    (i,x) ∈ newX z j D ↔ (i,swap z j x) ∈ D := by
  change (i,x) ∈ D.map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨⟨y,u⟩,h,he⟩
    change (y,swap z j u) = (i,x) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa using h
  · exact fun h => ⟨(i,swap z j x),h,by simp⟩

@[simp] lemma regularX (D : Edges V) :
    regular d (newX z j D) ↔ regular d D :=
  shift_regular (Equiv.refl V) (swap z j) ((fun _ => Equiv.refl V),D)

omit [Fintype V] in
lemma ok_swap (hj : j ≠ z) :
    ok (insert z (B.map (swap z j).toEmbedding)) f ↔
    clear j (insert z B) f ∧ Function.Injective f ∧ (z ∈ B → ∀ k, f k ≠ j) := by
  have hx (x : V) : x ∈ B.map (swap z j).toEmbedding ↔ swap z j x ∈ B := by
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · exact fun h => ⟨_,h,by simp⟩
  simp only [ok,clear,mem_insert,hx,not_or]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨⟨fun _ _ _ => @hi _ _, fun k hk => ⟨(h k).1,?_⟩⟩,hi,?_⟩
    · simpa only [swap_apply_of_ne_of_ne (h k).1 hk] using (h k).2
    · intro hB k he
      apply (h k).2
      rwa [he,swap_apply_right]
  · rintro ⟨⟨_,h⟩,hi,hB⟩
    refine ⟨hi,fun k => ?_⟩
    by_cases e : f k=j
    · rw [e,swap_apply_right]
      exact ⟨hj,fun h' => hB h' k e⟩
    · rw [swap_apply_of_ne_of_ne (h k e).1 e]
      exact h k e

omit [Fintype V] in
lemma single_marks (hc : clear j B f) : Function.Injective f ↔ #(marks j f) ≤ 1 := by
  rw [Finset.card_le_one]
  simp only [mem_marks]
  constructor
  · intro h k hk l hl
    exact h (hk.trans hl.symm)
  · intro h k l e
    by_cases he : f k = j
    · exact h k he l (e.symm.trans he)
    · exact hc.1 k l he e

omit [Fintype V] in
lemma zero_marks : (∀ k, f k ≠ j) ↔ #(marks j f)=0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp

lemma lineX (D : Edges V) (i : V) :
    line (newX z j D) i = (line D i).map (swap z j).toEmbedding := by
  ext x
  simp

end Migrate
