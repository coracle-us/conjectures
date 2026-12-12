import BellRows

/-! # Weighted matrix and trace identities over the two Pauli indices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def weight (n m : ℝ) (i : Fin 4) : ℝ := if i=0 then n else m

theorem weight_zero (n m : ℝ) : weight n m 0 = n := rfl

theorem weight_succ (n m : ℝ) (a : Fin 3) : weight n m a.succ = m :=
  if_neg (Fin.succ_ne_zero _)

theorem R_add (x y u v : ℝ) : R x y + R u v = R (x+u) (y+v) := by
  rw [R,R,R,add_smul,add_smul]
  abel

theorem R_scale (r x y : ℝ) : r • R x y = R (r*x) (r*y) := by
  rw [R,smul_add,smul_smul,smul_smul,R]

theorem A_axes (z : ℝ) : (∑ a : Fin 3, ∑ b : Fin 3, A a.succ b.succ z) = R 3 13 := by
  have he (a b : Fin 3) :
      A a.succ b.succ z = (if a=b then A a.succ a.succ z else 0) +
        (if a=b then 0 else A a.succ b.succ z) := by
    by_cases h : a=b
    · subst b
      simp
    · simp [h]
  conv_lhs =>
    arg 2; ext a; arg 2; ext b; rw [he a b]
  simp only [sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,A_equal_axes,
    A_different_axes,R_add]
  norm_num

theorem weighted_pairs {E : Type} [AddCommMonoid E] [Module ℝ E] (f : Fin 4 → Fin 4 → E)
    (ng mg nh mh : ℝ) :
    (∑ i, ∑ j, (weight ng mg i * weight nh mh j) • f i j) =
    ((ng*nh) • f 0 0 + (ng*mh) • ∑ b : Fin 3, f 0 b.succ) +
    ((mg*nh) • (∑ a : Fin 3, f a.succ 0) + (mg*mh) • ∑ a : Fin 3, ∑ b : Fin 3, f a.succ b.succ) := by
  have head (g : Fin 4 → E) : ∑ i, g i = g 0 + ∑ a : Fin 3, g a.succ := Fin.sum_univ_succ _
  simp only [head,weight_zero,weight_succ,sum_add_distrib,← Finset.smul_sum]

theorem total (ng mg nh mh z : ℝ) :
    (∑ i, ∑ j, (weight ng mg i * weight nh mh j) • A i j z) =
      R (3*ng*nh + 3*mg*mh + 2*(3*(ng*mh+mg*nh))*z)
        (ng*nh + 13*mg*mh + 2*(3*(ng*mh+mg*nh))/(3*z)) := by
  rw [weighted_pairs (fun i j => A i j z),A_zero,A_mixed_left,A_mixed_right,A_axes]
  simp only [R_scale,R_add]
  congr 1
  · ring
  · simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem total_dual (ng mg nh mh x y : ℝ) :
    (∑ i, ∑ j, weight ng mg i * weight nh mh j * payout i j x y) =
      (3*ng*nh + 3*mg*mh)*x^2 + 4*(3*(ng*mh+mg*nh))*x*y + 3*(ng*nh + 13*mg*mh)*y^2 := by
  simp only [Fin.sum_univ_four,weight,payout]
  norm_num [Fin.ext_iff]
  ring

end Bell

#print axioms Bell.weight_zero
#print axioms Bell.weight_succ
#print axioms Bell.R_add
#print axioms Bell.R_scale
#print axioms Bell.A_axes
#print axioms Bell.weighted_pairs
#print axioms Bell.total
#print axioms Bell.total_dual
