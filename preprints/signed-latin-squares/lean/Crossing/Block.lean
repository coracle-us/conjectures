import Crossing.Frame
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Trail Pivot Migrate
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable {z i j : V} {D : Edges V} {t : Box V}

omit [Fintype V] in
lemma cell_flip (h : frame z i j D) {x y : V} (hx : x≠z) (hy : y≠z) :
    (x,y) ∈ flipX z i j D ↔ (x,y) ∈ D ∨ (x=i ∧ y=j) := by
  rw [mem_flip]
  by_cases hxi : x=i
  · subst x
    by_cases hyj : y=j
    · subst y; simp [corner,h.2.2.2.2.1]
    · simp [corner,hyj,swap_apply_of_ne_of_ne hy hyj]
  · simp [corner,hx,hxi]

def block (z i j : V) : Perm (Box V) := (Equiv.refl (Pack V)).prodCongr (flipX z i j)
def through (i j : V) (t : Box V) : Prop := ∃ k, t.1 k i = j

lemma fixed_block (p : ℕ) (h : frame z i j t.2) :
    fixed p z (block z i j t) z ↔ fixed p z t z ∧ ¬through i j t := by
  change fixed p z (t.1,flipX z i j t.2) z ↔ _
  simp only [fixed, openBox, reg_flip _ h,clear,mem_line,joined]
  constructor
  · rintro ⟨⟨hr,he⟩,hj⟩
    refine ⟨⟨⟨hr,fun x => ⟨(he x).1,?_⟩⟩,hj⟩,?_⟩
    · intro k hk e
      have hx : x ≠ z := fun H => hk (H.symm ▸ hj k)
      exact (he x).2 k hk ((cell_flip h hx hk).mpr (Or.inl e))
    · rintro ⟨k,heq⟩
      have hn : arm t.1 i k ≠ z := ne_of_eq_of_ne heq h.2.1
      exact (he i).2 k hn ((cell_flip h h.1 hn).mpr (Or.inr ⟨rfl,heq⟩))
  · rintro ⟨⟨⟨hr,he⟩,hj⟩,hh⟩
    refine ⟨⟨hr,fun x => ⟨(he x).1,?_⟩⟩,hj⟩
    intro k hk e
    have hx : x ≠ z := fun H => hk (H.symm ▸ hj k)
    rcases (cell_flip h hx hk).mp e with e|⟨rfl,hk'⟩
    · exact (he x).2 k hk e
    · exact hh ⟨k,hk'⟩

def thru (p : ℕ) (z i j : V) (t : Box V) :=
    br (frame z i j t.2 ∧ through i j t) * stamp p z t

lemma block_factor (p : ℕ) (z i j : V) (t : Box V) :
   br (mirror z i j (block z i j t).2) * stamp p z (block z i j t) =
      br (frame z i j t.2) * stamp p z t - thru p z i j t := by
  change br (mirror z i j (flipX z i j t.2)) * _ = _
  rw [flipped,stamp,thru]
  by_cases h : frame z i j t.2
  · rw [fixed_block p h]
    change br _ * (signP t.1 * _) = _
    by_cases ht : through i j t <;> simp [h,ht,stamp]
  · simp [h]

lemma sum_thru (p : ℕ) (z j : V) :
    (∑ t : Box V, (ticket z j t.2 - ticket z j (newX z j t.2)) * stamp p z t) =
      -∑ i, ∑ t, thru p z i j t := by
  simp only [ticket,reverse_frame,← sum_sub_distrib,sum_mul]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  have he := Equiv.sum_comp (block z i j)
    (fun t : Box V => br (mirror z i j t.2) * stamp p z t)
  rw [←he]
  simp_rw [block_factor]
  rw [sum_sub_distrib]
  ring

end Crossing
