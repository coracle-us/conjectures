import BellPaired

/-! # Exact row sums of the sixteen primal matrices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem R_complex (x y : ℝ) : R x y = (x:ℂ) • P + (y:ℂ) • Q := by
  apply Matrix.ext
  intro i j
  simp only [R,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem triple_sum (M : Op) : ∑ _ : Fin 3, M = (3:ℂ) • M := by
  rw [Fin.sum_univ_three]
  module

theorem A_zero (z : ℝ) : A 0 0 z = R 3 1 := by
  rw [A_diag,walk_zero,scalar_table,R_complex,Q,P]
  simp only [ite_true,Complex.ofReal_one,Complex.ofReal_ofNat]
  module

theorem A_equal_axes (z : ℝ) : ∑ a : Fin 3, A a.succ a.succ z = R 3 5 := by
  have he (a : Fin 3) : A a.succ a.succ z = (2:ℂ) • (1:Op) - D a * F := by
    rw [A_diag,walk_axis,scalar_table,if_pos rfl,if_neg (Fin.succ_ne_zero a),neg_one_smul,neg_neg]
  simp only [he,sum_sub_distrib,triple_sum,← Matrix.sum_mul,D_sum]
  rw [Matrix.sub_mul,Matrix.smul_mul,F_sq,Matrix.one_mul,R_complex,Q,P]
  push_cast
  module

theorem complement_count (f : Fin 3 → Op) :
    (∑ a, ∑ b, if a=b then 0 else f (other a b)) = (2:ℂ) • ∑ c, f c := by
  simp only [Fin.sum_univ_three]
  norm_num [Fin.ext_iff,other]
  change f 2 + f 1 + (f 2 + f 0) + (f 1 + f 0) = (2:ℂ) • f 0 + (2:ℂ) • f 1 + (2:ℂ) • f 2
  module

theorem A_different_axes (z : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, if a=b then 0 else A a.succ b.succ z) = R 0 8 := by
  have he (a b : Fin 3) :
      (if a=b then 0 else A a.succ b.succ z) = (if a=b then 0 else (1:Op) + D (other a b)) := by
    by_cases h : a=b
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,A_axis h]
  simp only [he]
  rw [complement_count (fun a => 1 + D a),sum_add_distrib,triple_sum,D_sum,R_complex,Q,P]
  push_cast
  module

theorem mixed_row (z : ℝ) :
    (∑ a : Fin 3, ((2*z:ℂ) • P + (1/z:ℂ) • (1 - D a - (2:ℂ) • P))) = R (6*z) (2/z) := by
  rw [sum_add_distrib,triple_sum,← Finset.smul_sum,sum_sub_distrib,sum_sub_distrib,
    triple_sum,triple_sum,D_sum,R_complex,Q,P]
  push_cast
  module

theorem A_mixed_left (z : ℝ) : ∑ a : Fin 3, A 0 a.succ z = R (6*z) (2/z) := by
  have he (a : Fin 3) : Mixed 0 a.succ a := Or.inl ⟨rfl,rfl⟩
  simp only [fun a => A_mixed (he a)]
  exact mixed_row z

theorem A_mixed_right (z : ℝ) : ∑ a : Fin 3, A a.succ 0 z = R (6*z) (2/z) := by
  have he (a : Fin 3) : Mixed a.succ 0 a := Or.inr ⟨rfl,rfl⟩
  simp only [fun a => A_mixed (he a)]
  exact mixed_row z

end Bell

#print axioms Bell.R_complex
#print axioms Bell.triple_sum
#print axioms Bell.A_zero
#print axioms Bell.A_equal_axes
#print axioms Bell.complement_count
#print axioms Bell.A_different_axes
#print axioms Bell.mixed_row
#print axioms Bell.A_mixed_left
#print axioms Bell.A_mixed_right
