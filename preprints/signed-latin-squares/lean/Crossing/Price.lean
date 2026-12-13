import Crossing.Parts
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Pivot
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

open CrossingSheet

def basic (p : ℕ) : ℤ := 6 * ((p-2)! : ℤ) * ((p-2)! : ℤ)

def bare (p : ℕ) (f : Fin N → Fin 3) :=
   f 0 = 0 ∧ #(univ.filter (fun x => f x = 2))=4 ∧ #(univ.filter (fun x => f x = 1))=p-2

lemma basic_sort (hp : 5 ≤ p) (hn : N=2*p+1) (i : Fin N) (hi : i≠0)
    (f : Fin N → Fin 3) (hf : bare p f) (h2i : f i = 2) :
    cost (tags i f) = basic p := by
  let T (k : Fin 5) := univ.filter (fun x => tags i f x = k)
  have h0 : T 0 = {0} := by ext x; simp [T,tag0]
  have h1 : T 1 = {i} := by
    ext x
    simp only [T,mem_filter,mem_univ,true_and,mem_singleton]
    unfold tags
    have hf0 := hf.1
    split_ifs <;> grind
  have h2 : T 2 = (univ.filter (fun x => f x=2)).erase i := by
    ext x
    simp only [T,mem_erase,mem_filter,mem_univ,true_and]
    unfold tags
    have hf0 := hf.1
    split_ifs <;> grind
  have h3 : T 3 = ((univ.filter (fun x => f x=1)).erase 0).erase i := by
    ext x
    simp only [T,mem_erase,mem_filter,mem_univ,true_and]
    unfold tags
    have hf0 := hf.1
    split_ifs <;> grind
  have hc2 : #(T 2) = 3 := by
    rw [h2,card_erase_eq_ite,hf.2.1]
    simp [h2i]
  have hc3 : #(T 3) = p-2 := by
    simp [h3,hf.2.2,hf.1,h2i]
  have hc : N = #(T 0) + (#(T 1) + (#(T 2) + (#(T 3) + #(T 4)))) := by
    have he := card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
       (show Set.MapsTo (tags i f) _ _ from fun _ _ => mem_univ _)
    rw [card_univ,Fintype.card_fin] at he
    change N = ∑ k, #(T k) at he
    simpa [Fin.sum_univ_succ] using he
  have hcost : cost (tags i f) = ((#(T 2))! : ℤ) * ((#(T 3))! : ℤ) * ((#(T 4))! : ℤ) := by
    change ((∏ k : Fin 5, (#(T k))! : ℕ) : ℤ) = _
    rw [show ∏ k, (#(T k))! = (#(T 0))! * ((#(T 1))! *
      ((#(T 2))! * ((#(T 3))! * (#(T 4))!))) by simp [Fin.prod_univ_succ]]
    rw [h0,h1,card_singleton,card_singleton]
    simp [mul_assoc]
  rw [h0,h1,card_singleton,card_singleton,hc2,hc3] at hc
  rw [hcost,hc2,hc3,show #(T 4) = p-2 by omega]
  rfl

variable {t : Packet N} {i j : Fin N}
lemma bare_col (ht : allowed (p-2) t) (hj : j≠0) (hm : (0,j) ∉ t.2) :
    bare p (fun x => crossing t x j) := by
  have hin (k : K) : (t.1 k).symm j ≠ 0 :=
     fun e => hj (((t.1 k).symm_apply_eq.mp e).trans (ht.2.1 k))
  have h1 : crossing t 0 j = 0 := by
    have hn : ¬∃ k, t.1 k 0 = j := by
      rintro ⟨k,e⟩
      exact hj (e.symm.trans (ht.2.1 k))
    simp [crossing,hn,hm]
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


lemma costs (hp : 5 ≤ p) (hn : N=2*p+1) {w : Cut N} (hw : mix p w) :
    cost (rows w) = basic p ∧ cost (cols w) = charge p 2 := by
  obtain ⟨ht,_,⟨⟨hi,hx⟩,⟨hj,hy⟩⟩,hz⟩ := hw
  refine ⟨basic_sort hp hn _ hi _ (bare_col ht hj hy) hz,?_⟩
  rw [←hz]
  exact charge_sort hp hn _ hj _ (sized_row ht hi hx)

end Crossing
