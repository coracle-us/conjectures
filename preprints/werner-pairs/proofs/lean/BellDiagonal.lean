import BellValues

/-! # The four equal-index pairs -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem walk_zero : walk 0 0 = F := by
  rw [walk,W,U_zero,one_kronecker_one,Matrix.one_mul]

theorem walk_axis (a : Fin 3) : walk a.succ a.succ = -(D a * F) := by
  rw [walk,W,U_succ,smul_kronecker,kronecker_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
    Matrix.neg_mul,D]

theorem walk_diag_adj (i : Fin 4) : (walk i i)ᴴ = walk i i := by
  cases i using Fin.cases with
  | zero => exact walk_zero.symm ▸ F_adj
  | succ a =>
    rw [walk_axis,conjTranspose_neg,conjTranspose_mul,F_adj,D_adj,D,F_tensor]

theorem walk_diag_P (i : Fin 4) : walk i i * P = -P := by
  cases i using Fin.cases with
  | zero => rw [walk_zero,F_P]
  | succ a => rw [walk_axis,Matrix.neg_mul,Matrix.mul_assoc,F_P,Matrix.mul_neg,D_P,neg_neg]

theorem P_walk_diag (i : Fin 4) : P * walk i i = -P := by
  have hh := congrArg Matrix.conjTranspose (walk_diag_P i)
  rwa [conjTranspose_mul,P_adj,walk_diag_adj,conjTranspose_neg,P_adj] at hh

theorem walk_trace (i j : Fin 4) : (walk i j).trace = 2 * scalar i j := by
  rw [walk,W,swap_trace,scalar,delta]
  ring

theorem test_diag (i : Fin 4) : test i i = walk i i := by
  rw [test,C_hermitian_part]
  change (1/2:ℂ) • (walk i i + (walk i i)ᴴ) = _
  rw [walk_diag_adj]
  module

theorem block_diag (i : Fin 4) :
    block i i = (2:ℂ) • walk i i - scalar i i • (1:Op) := by
  rw [block_eq,walk_diag_adj]
  module

theorem diag_sign (i : Fin 4) : scalar i i = 1 ∨ scalar i i = -1 := by
  simp only [scalar_table,ite_true]
  split <;> simp

theorem A_diag (i : Fin 4) (z : ℝ) :
    A i i z = (2:ℂ) • (1:Op) - scalar i i • walk i i := by
  rw [basic_A,block_diag]
  rcases diag_sign i with h|h <;> rw [h] <;> module

theorem A_diag_product (i : Fin 4) (z : ℝ) :
    block i i * test i i = A i i z := by
  have hi := block_unitary i i
  rw [walk_diag_adj] at hi
  rw [block_diag,test_diag,A_diag,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    hi]

theorem A_diag_positive (i : Fin 4) (z : ℝ) :
    (A i i z + block i i).PosSemidef ∧ (A i i z - block i i).PosSemidef := by
  have he : (1 + test i i).PosSemidef ∧ (1 - test i i).PosSemidef :=
    core (basis_unit i) (basis_unit i)
  rw [test_diag] at he
  have hn : 0 ≤ 2 - scalar i i ∧ 0 ≤ 2 + scalar i i := by
    rcases diag_sign i with h|h <;> rw [h] <;> norm_num [Complex.nonneg_iff]
  rw [A_diag,block_diag]
  constructor
  · convert he.1.smul hn.1 using 1
    module
  · convert he.2.smul hn.2 using 1
    module

theorem A_diag_P (i : Fin 4) (z : ℝ) : A i i z * P = (2 + scalar i i) • P := by
  rw [A_diag,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,walk_diag_P]
  module

theorem A_diag_trace (i : Fin 4) (z : ℝ) : (A i i z).trace = 6 := by
  rw [A_diag,trace_sub,trace_smul,trace_smul,trace_four,walk_trace]
  rcases diag_sign i with h|h <;> rw [h] <;> norm_num

theorem diagonal_certified (i : Fin 4) (z : ℝ) :
    Certified (block i i) (test i i) (A i i z) (pValue i i z) (qValue i i z)
      (payout i i) := by
  obtain ⟨hp,hm⟩ := A_diag_positive i z
  have hP : (A i i z * P).trace = 2 + scalar i i := by
    rw [A_diag_P,trace_smul,P_trace,smul_eq_mul,mul_one]
  have hQ : (A i i z * Q).trace = 4 - scalar i i := by
    rw [trace_Q,A_diag_trace,hP]
    ring
  refine ⟨hp,hm,?_,?_,?_⟩
  · rw [hP,scalar_table]
    by_cases h : i = 0 <;> norm_num [pValue,h]
  · rw [hQ,scalar_table]
    by_cases h : i = 0 <;> norm_num [qValue,h]
  · intro x y
    have hc : test i i * P = P * test i i := by rw [test_diag,walk_diag_P,P_walk_diag]
    rw [dual_commute (A_diag_product i z) hc,hP,hQ,scalar_table]
    by_cases h : i = 0 <;> simp [payout,h] <;> ring

end Bell

#print axioms Bell.walk_zero
#print axioms Bell.walk_axis
#print axioms Bell.walk_diag_adj
#print axioms Bell.walk_diag_P
#print axioms Bell.P_walk_diag
#print axioms Bell.walk_trace
#print axioms Bell.test_diag
#print axioms Bell.block_diag
#print axioms Bell.diag_sign
#print axioms Bell.A_diag
#print axioms Bell.A_diag_product
#print axioms Bell.A_diag_positive
#print axioms Bell.A_diag_P
#print axioms Bell.A_diag_trace
#print axioms Bell.diagonal_certified
