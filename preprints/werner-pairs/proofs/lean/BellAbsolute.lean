import BellPaired
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! # Operator absolute values in the first three rows -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem A_diag_square (i : Fin 4) (z : ℝ) :
    A i i z * A i i z = block i i * block i i := by
  have hu := block_unitary i i
  rw [walk_diag_adj] at hu
  have hc : walk i i * block i i = block i i * walk i i := by
    rw [block_diag,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [← A_diag_product i z,test_diag,← Matrix.mul_assoc,Matrix.mul_assoc _ (walk i i) (block i i),
    hc,← Matrix.mul_assoc,Matrix.mul_assoc _ (walk i i) (walk i i),hu,Matrix.mul_one]

theorem A_axis_square {a b : Fin 3} (h : a ≠ b) (z : ℝ) :
    A a.succ b.succ z * A a.succ b.succ z = block a.succ b.succ * block a.succ b.succ := by
  rw [A_axis h,← pow_two (block a.succ b.succ),block_square (succ_ne h) (axis_walk_square h) (D_adj _),
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,D_sq]
  module

theorem A_diag_abs (i : Fin 4) {z : ℝ} (hz : 0 < z) : A i i z = CFC.abs (block i i) := by
  rw [CFC.abs,star_eq_conjTranspose,block_adj,← A_diag_square i z,
    CFC.sqrt_mul_self _ (A_positive i i hz).nonneg]

theorem A_axis_abs {a b : Fin 3} (h : a ≠ b) {z : ℝ} (hz : 0 < z) :
    A a.succ b.succ z = CFC.abs (block a.succ b.succ) := by
  rw [CFC.abs,star_eq_conjTranspose,block_adj,← A_axis_square h z,
    CFC.sqrt_mul_self _ (A_positive _ _ hz).nonneg]

end Bell

#print axioms Bell.A_diag_square
#print axioms Bell.A_axis_square
#print axioms Bell.A_diag_abs
#print axioms Bell.A_axis_abs
