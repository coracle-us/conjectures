import Pivot.Cut
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


variable (p : ℕ) (a : Fin 2) (z : Fin 3) (w : Cut N)
def summand (w : Cut N) (u v : Perm (Fin N)) :=
    br (u 0=0) * br (v 0=0) * sub p a z (slide u v w)

lemma matrix (u v : Perm (Fin N)) :
   summand p a z w u v = raw p a z w *
    (br (u 0=0) * br (Monotone (rows w ∘ u.symm))) *
    (br (v 0=0) * br (Monotone (cols w ∘ v.symm))) := by
  by_cases hu : u 0=0
  · by_cases hv : v 0=0
    · have hs : sgn (slide u v w).1 = sgn w.1 := shift_sgn u v w.1
      rw [summand,sub,ordering _ _ _ hu hv,raw,good_shift _ _ _ hu hv,hs,raw,br_and]
      ring
    · rw [summand,brF hv]
      ring
  · rw [summand,brF hu]
    ring

lemma by_box (hp : 5 ≤ p) (hn : N=2*p+1) :
    (∑ u, ∑ v, summand p a z w u v) = raw p a z w * (charge p z)^2 := by
  simp_rw [matrix,← mul_sum,← sum_mul,← mul_sum]
  have hr : (∑ u : Perm (Fin N), br (u 0=0) * br (Monotone (rows w ∘ u.symm))) = cost (rows w) :=
    count_sorted _ _
  have hc : (∑ v : Perm (Fin N), br (v 0=0) * br (Monotone (cols w ∘ v.symm))) = cost (cols w) :=
    count_sorted _ _
  rw [hr,hc]
  by_cases h : good p a z w
  · obtain ⟨r,c⟩ := prices hp hn h
    rw [r,c]
    ring
  · simp [raw,brF h]

lemma by_perm (u v : Perm (Fin (2*p+1))) :
    (∑ w, summand p a z w u v) = br (u 0=0) * br (v 0=0) * D p a z := by
  unfold summand
  rw [← mul_sum,Equiv.sum_comp (slide u v),sub_sum]

theorem ratio (hp : 5 ≤ p) :
    crossSum p a z * charge p z ^ 2 = (((2*p)! : ℤ)^2) * D p a z := by
  unfold crossSum
  rw [sum_mul]
  simp_rw [← by_box p a z _ hp rfl]
  rw [sum_comm]
  simp_rw [sum_comm (s:=(univ : Finset (Cut (2*p+1)))),by_perm,← sum_mul,← mul_sum,
    fixing,← sum_mul,fixing]
  ring

end Pivot
