import Crossing.Price
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Crossing
open Finset Equiv Pivot
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}

open CrossingSheet

variable (u v : Perm (Fin N)) (w : Cut N)
lemma mix_shift (hu : u 0=0) (hv : v 0=0) :
    mix p (slide u v w) ↔ mix p w := by
  obtain ⟨t,i,j⟩ := w
  have hx : (0,0) ∈ (shift u v t).2 ↔ (0,0) ∈ t.2 := by
    simpa only [hu,hv] using shift_D u v t 0 0
  have hi : (u i,0) ∈ (shift u v t).2 ↔ (i,0) ∈ t.2 := by
    simpa only [hv] using shift_D u v t i 0
  have hj : (0,v j) ∈ (shift u v t).2 ↔ (0,j) ∈ t.2 := by
    simpa only [hu] using shift_D u v t 0 j
  have eu : u i = 0 ↔ i=0 := by simpa only [hu] using u.apply_eq_iff_eq (x:=i) (y:=0)
  have ev : v j = 0 ↔ j=0 := by simpa only [hv] using v.apply_eq_iff_eq (x:=j) (y:=0)
  change mix p (shift u v t,u i,v j) ↔ _
  simp only [mix,allowed_shift u v t hu hv,PivotSheet.bit,hx,pattern,hi,hj,ne_eq,eu,ev,cr_shift]


def post (p : ℕ) (w : Cut N) :=
   score p w * br (ordered w.1 w.2.1 w.2.2)

lemma post_sum (p : ℕ) :
    (∑ w : Cut (2*p+1), post p w) = U p := by
  classical
  rw [Fintype.sum_prod_type,U]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [post,score,mul_assoc,←br_and]
  have one (P : Prop) [Decidable P] : sgn t * br P = if P then sgn t else 0 := by
    by_cases h : P <;> simp [h]
  exact one ((allowed (p-2) t ∧ PivotSheet.bit t = 0 ∧ pattern t i j ∧ crossing t i j=2) ∧ ordered t i j)


variable (p : ℕ) (w : Cut N)
def summand (w : Cut N) (u v : Perm (Fin N)) :=
    br (u 0=0) * br (v 0=0) * post p (slide u v w)

lemma matrix (u v : Perm (Fin N)) :
   summand p w u v = score p w *
    (br (u 0=0) * br (Monotone (rows w ∘ u.symm))) *
    (br (v 0=0) * br (Monotone (cols w ∘ v.symm))) := by
  by_cases hu : u 0=0
  · by_cases hv : v 0=0
    · have hs : sgn (slide u v w).1 = sgn w.1 := shift_sgn u v w.1
      rw [summand,post,ordering _ _ _ hu hv,score,mix_shift _ _ _ hu hv,hs,score,br_and]
      ring
    · rw [summand,brF hv]
      ring
  · rw [summand,brF hu]
    ring

lemma by_box (hp : 5 ≤ p) (hn : N=2*p+1) :
    (∑ u, ∑ v, summand p w u v) = score p w * (basic p * charge p 2) := by
  simp_rw [matrix,← mul_sum,← sum_mul,← mul_sum]
  have hr : (∑ u : Perm (Fin N), br (u 0=0) * br (Monotone (rows w ∘ u.symm))) = cost (rows w) :=
    count_sorted _ _
  have hc : (∑ v : Perm (Fin N), br (v 0=0) * br (Monotone (cols w ∘ v.symm))) = cost (cols w) :=
    count_sorted _ _
  rw [hr,hc]
  by_cases h : mix p w
  · obtain ⟨r,c⟩ := costs hp hn h
    rw [r,c]
    ring
  · simp [score,brF h]

lemma by_perm (u v : Perm (Fin (2*p+1))) :
    (∑ w, summand p w u v) = br (u 0=0) * br (v 0=0) * U p := by
  unfold summand
  rw [← mul_sum,Equiv.sum_comp (slide u v),post_sum]

theorem mixed_ratio (hp : 5 ≤ p) :
    before p * (basic p * charge p 2) = (((2*p)! : ℤ)^2) * U p := by
  unfold before
  rw [sum_mul]
  simp_rw [← by_box p _ hp rfl]
  rw [sum_comm]
  simp_rw [sum_comm (s:=(univ : Finset (Cut (2*p+1)))),by_perm,← sum_mul,← mul_sum,
    fixing,← sum_mul,fixing]
  ring


end Crossing
