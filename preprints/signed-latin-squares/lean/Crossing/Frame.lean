import Crossing.Dual
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Trail Pivot Migrate
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable {z i j : V} {D : Edges V}

/-- Outside the ordinary crossing, three fixed entries and a prescribed zero. -/
def frame (z i j : V) (D : Edges V) : Prop :=
   i ≠ z ∧ j ≠ z ∧ (z,z) ∉ D ∧ (z,j) ∈ D ∧ (i,z) ∈ D ∧ (i,j) ∉ D

def mirror (z i j : V) (D : Edges V) : Prop :=
   i ≠ z ∧ j ≠ z ∧ (z,z) ∈ D ∧ (z,j) ∉ D ∧ (i,z) ∉ D ∧ (i,j) ∈ D

omit [Fintype V] in
@[simp] lemma reverse_frame : mirror z i j (newX z j D) ↔ frame z i j D := by
  simp [frame,mirror]
  tauto

def ticket (z j : V) (D : Edges V) := ∑ i, br (mirror z i j D)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma equiv_mirror (a b : V ≃ W) (z i j : V) (t : Box V) (he : a z=b z) :
   mirror (a z) (a i) (b j) (shift a b t).2 ↔ mirror z i j t.2 := by
  have hz : b j = a z ↔ j=z := by rw [he,b.apply_eq_iff_eq]
  have h0 := shift_D a b t z z
  have hi := shift_D a b t i z
  rw [←he] at h0 hi
  simp only [mirror,shift_D,a.apply_eq_iff_eq,hz,h0,hi,ne_eq]

def corner (z i j : V) (x : V) : Perm V :=
   if x=z ∨ x=i then swap z j else Equiv.refl V

omit [Fintype V] in
lemma corner_inv (z i j x y : V) : corner z i j x (corner z i j x y) = y := by
  unfold corner
  split <;> simp

def flipX (z i j : V) : Perm (Edges V) :=
   (show Perm (V × V) from {
     toFun := fun u => (u.1,corner z i j u.1 u.2)
     invFun := fun u => (u.1,corner z i j u.1 u.2)
     left_inv := fun ⟨x,y⟩ => Prod.ext rfl (corner_inv z i j x y)
     right_inv := fun ⟨x,y⟩ => Prod.ext rfl (corner_inv z i j x y) }).finsetCongr

omit [Fintype V] in
@[simp] lemma mem_flip (x y : V) :
    (x,y) ∈ flipX z i j D ↔ (x,corner z i j x y) ∈ D := by
  change (x,y) ∈ D.map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨⟨r,s⟩,he,hh⟩
    change (r,corner z i j r s) = (x,y) at hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rwa [corner_inv]
  · exact fun h => ⟨_,h,Prod.ext rfl (corner_inv z i j x y)⟩

omit [Fintype V] in
lemma flipped : mirror z i j (flipX z i j D) ↔ frame z i j D := by
  simp [mirror,frame,corner]
  tauto

omit [Fintype V] in
lemma mem_flip' (h : frame z i j D) (x y : V) :
    (x,y) ∈ flipX z i j D ↔ ((if y=z ∨ y=j then swap z i else Equiv.refl V) x,y) ∈ D := by
  obtain ⟨hi,hj,hzz,hzj,hiz,hij⟩ := h
  rw [mem_flip]
  by_cases ex : x=z
  · subst x
    by_cases ey : y=z
    · subst y
      simp [corner,hzj,hiz]
    by_cases ey' : y=j
    · subst y
      simp [corner,hzz,hij]
    simp [corner,ey,ey',swap_apply_of_ne_of_ne ey ey']
  by_cases ex' : x=i
  · subst x
    by_cases ey : y=z
    · subst y
      simp [corner,hzz,hij]
    by_cases ey' : y=j
    · subst y
      simp [corner,hzj,hiz]
    simp [corner,ey,ey',swap_apply_of_ne_of_ne ey ey']
  simp only [corner,ex,ex',or_self,ite_false,Equiv.refl_apply]
  split <;> simp [swap_apply_of_ne_of_ne ex ex']

lemma reg_flip (d : ℕ) (h : frame z i j D) :
    regular d (flipX z i j D) ↔ regular d D := by
  have h1 (x : V) : row (flipX z i j D) x = row D x := by
    rw [row,row,card_filter,card_filter]
    refine Fintype.sum_equiv (corner z i j x) _ _ fun y => ?_
    simp
  have h2 (y : V) : col (flipX z i j D) y = col D y := by
    rw [col,col,card_filter,card_filter]
    refine Fintype.sum_equiv (if y=z ∨ y=j then swap z i else Equiv.refl V) _ _ fun x => ?_
    simp only [mem_flip' h]
  simp only [regular,h1,h2]

end Crossing
