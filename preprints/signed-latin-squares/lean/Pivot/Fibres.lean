import Pivot.Sort
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


def charge (p : ℕ) (z : Fin 3) : ℤ :=
  if z=2 then 6 * ((p-3)! : ℤ) * ((p-1)! : ℤ)
  else if z=1 then 24 * ((p-4)! : ℤ) * ((p-1)! : ℤ)
  else 24 * ((p-3)! : ℤ) * ((p-2)! : ℤ)

def sized (p : ℕ) (f : Fin N → Fin 3) :=
   f 0 = 1 ∧ #(univ.filter (fun x => f x = 2))=4 ∧ #(univ.filter (fun x => f x = 1))=p-2

lemma charge_sort (hp : 5 ≤ p) (hn : N=2*p+1) (i : Fin N) (hi : i≠0)
    (f : Fin N → Fin 3) (hf : sized p f) :
    cost (tags i f) = charge p (f i) := by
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
  have hc2 : #(T 2) = if f i = 2 then 3 else 4 := by
    rw [h2,card_erase_eq_ite,hf.2.1]
    simp
  have hc3 : #(T 3) = if f i = 1 then p-4 else p-3 := by
    simp only [h3,card_erase_eq_ite,hf.2.2]
    simp [hi,hf.1]
    split <;> omega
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
  rw [hcost,hc2,hc3,charge]
  generalize f i = u at hc ⊢
  fin_cases u <;> norm_num at hc ⊢
  · exact Or.inl (by rw [show #(T 4) = p-2 by omega])
  · exact Or.inl (by rw [show #(T 4) = p-1 by omega])
  · exact Or.inl (by rw [show #(T 4) = p-1 by omega])

end Pivot
