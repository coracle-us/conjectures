import Pivot.Trace
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


def smallK (p : ℕ) (a : Fin 2) :=
  ∑ t : Packet (2*p+1), sgn t * br (allowed (p-2) t ∧ PivotSheet.bit t = a)

lemma sum_br {A : Type} [Fintype A] (x : A) : (∑ y, br (x=y)) = 1 := by
  classical
  exact sum_eq_single_of_mem x (mem_univ _) (fun y _ hn => brF (Ne.symm hn)) |>.trans (brT rfl)

theorem smallK_sum (p : ℕ) : smallK p 0 + smallK p 1 = PivotSheet.K p := by
  classical
  rw [← Fin.sum_univ_two (smallK p)]
  unfold smallK PivotSheet.K
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [br_and,←mul_sum,sum_br,mul_one]
  by_cases h : allowed (p-2) t <;> simp [h]

lemma count_other (X : Fin N → Prop) [DecidablePred X] :
    (∑ i, br (i ≠ 0 ∧ X i)) = ((#((univ.filter X).erase 0) : ℕ) : ℤ) := by
  classical
  have he : (univ.filter X).erase 0 = univ.filter fun i => i ≠ 0 ∧ X i := by
    ext i; simp
  rw [he,count,Fintype.card_subtype]

lemma choices (t : Packet N) (h : allowed d t) (e : PivotSheet.bit t = a) :
   (∑ i, ∑ j, br (marked t i j)) = ((d - a.val : ℕ) : ℤ)^2 := by
  simp only [marked,br_and]
  -- Keep the two one-variable tests grouped when factoring.
  simp_rw [←mul_sum,←sum_mul]
  simp_rw [←br_and]
  rw [count_other,count_other]
  simp only [card_erase_eq_ite,mem_filter,mem_univ,true_and,(h.1 0).1,(h.1 0).2]
  rw [←e]
  unfold PivotSheet.bit
  split_ifs <;> simp [sq]

lemma one_cross (t : Packet N) (p : ℕ) (a : Fin 2) (i j : Fin N) :
   (∑ z, raw p a z (t,i,j)) =
     sgn t * br (allowed (p-2) t ∧ PivotSheet.bit t=a) * br (marked t i j) := by
  simp only [raw,good,br_and]
  simp_rw [←mul_sum,sum_br]
  ring

theorem sum_cross (p : ℕ) (a : Fin 2) :
    (∑ z, crossSum p a z) = smallK p a * (((p-2-a.val : ℕ) : ℤ)^2) := by
  unfold crossSum smallK
  rw [sum_comm,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [one_cross,←mul_sum]
  by_cases ht : allowed (p-2) t ∧ PivotSheet.bit t=a
  · rw [choices t ht.1 ht.2]
  · rw [brF ht,mul_zero,zero_mul,zero_mul]

end Pivot
