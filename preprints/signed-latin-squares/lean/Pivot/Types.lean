import Pivot.Fibres
import Pivot.Digit
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


abbrev Cut (N : ℕ) := Packet N × Fin N × Fin N
def good (p : ℕ) (a : Fin 2) (z : Fin 3) (w : Cut N) :=
  allowed (p-2) w.1 ∧ PivotSheet.bit w.1 = a ∧ marked w.1 w.2.1 w.2.2 ∧
    crossing w.1 w.2.1 w.2.2 = z
def rows (w : Cut N) := tags w.2.1 (fun x => crossing w.1 x w.2.2)
def cols (w : Cut N) := tags w.2.2 (fun x => crossing w.1 w.2.1 x)

variable {t : Packet N} {i j : Fin N}

omit [NeZero N] in
lemma cross_marks (t : Packet N) (i j : Fin N) :
    crossing t i j = 2 ↔ ∃ k, t.1 k i = j := by
  unfold crossing
  split_ifs <;> simp_all

lemma cross_X (ht : allowed d t) (hi : i≠0) :
    crossing t i j = 1 ↔ (i,j) ∈ t.2 := by
  unfold crossing
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    simp [(ht.2.2 i hi).2 k]
  · simp_all
  · simp_all

lemma cross_left (ht : allowed d t) (hj : j≠0) (hm : (0,j) ∈ t.2) :
    crossing t 0 j = 1 := by
  have hn : ¬∃ k, t.1 k 0 = j := by
    rintro ⟨k,e⟩
    exact hj (e.symm.trans (ht.2.1 k))
  simp [crossing,hn,hm]

lemma sized_row (ht : allowed (p-2) t) (hi : i≠0) (hm : (i,0) ∈ t.2) :
    sized p (fun x => crossing t i x) := by
  refine ⟨(cross_X ht hi).mpr hm,?_,?_⟩
  · have hh : univ.filter (fun j => crossing t i j = 2) = univ.image (fun k => t.1 k i) := by
      ext x
      simp [cross_marks]
    rw [hh,card_image_of_injective _ (ht.2.2 i hi).1,card_univ,Fintype.card_fin]
  · have hh : univ.filter (fun j => crossing t i j = 1) = univ.filter (fun j => (i,j) ∈ t.2) := by
      ext x
      simp [cross_X ht hi]
    rw [hh]
    exact (ht.1 i).1

lemma sized_col (ht : allowed (p-2) t) (hj : j≠0) (hm : (0,j) ∈ t.2) :
    sized p (fun x => crossing t x j) := by
  have hin (k : K) : (t.1 k).symm j ≠ 0 :=
     fun e => hj (((t.1 k).symm_apply_eq.mp e).trans (ht.2.1 k))
  have h1 := cross_left ht hj hm
  refine ⟨h1,?_,?_⟩
  · have he : univ.filter (fun i => crossing t i j = 2) = univ.image (fun k => (t.1 k).symm j) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_image,cross_marks,Equiv.symm_apply_eq]
      exact exists_congr fun _ => eq_comm
    have hI : Function.Injective (fun k => (t.1 k).symm j) := by
      intro k l e
      apply (ht.2.2 _ (hin k)).1
      dsimp only at e ⊢
      rw [Equiv.apply_symm_apply,e,Equiv.apply_symm_apply]
    rw [he,card_image_of_injective _ hI,card_univ,Fintype.card_fin]
  · have he : univ.filter (fun i => crossing t i j = 1) = univ.filter (fun i => (i,j) ∈ t.2) := by
      ext i
      by_cases h : i=0
      · subst i
        simp [hm,h1]
      · simp [cross_X ht h]
    rw [he]
    exact (ht.1 j).2

lemma prices (hp : 5 ≤ p) (hn : N = 2*p+1) {w : Cut N} (hw : good p a z w) :
   cost (rows w) = charge p z ∧ cost (cols w) = charge p z := by
  obtain ⟨ht,_,⟨⟨hi,hx⟩,⟨hj,hy⟩⟩,hz⟩ := hw
  rw [← hz]
  exact ⟨charge_sort hp hn _ hi _ (sized_col ht hj hy),
         charge_sort hp hn _ hj _ (sized_row ht hi hx)⟩

end Pivot
