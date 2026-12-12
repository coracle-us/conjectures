import BellExchange

/-! # The six ordered pairs with exactly one nonidentity Pauli axis -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {i j : Fin 4} {a : Fin 3}

theorem mixed_compression (a : Fin 3) : Q * (1-D a) * Q = 1 - D a - (2:ℂ) • P := by
  rw [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub P,P_D,Matrix.mul_one,Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,D_P,Matrix.sub_mul,
    Matrix.neg_mul,P_sq]
  module

theorem A_mixed (h : Mixed i j a) (z : ℝ) :
    A i j z = (2*z:ℂ) • P + (1/z:ℂ) • (1 - D a - (2:ℂ) • P) := by
  have he : (1/(2*z):ℂ)*2 = 1/z := by
    rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  rw [mixed_A i j (mixed_ne h) (mixed_zero h),mixed_block_square h,Matrix.mul_smul,
    Matrix.smul_mul,mixed_compression,smul_smul,he]

theorem A_mixed_P (h : Mixed i j a) (z : ℝ) : A i j z * P = (2*z:ℂ) • P := by
  rw [mixed_A i j (mixed_ne h) (mixed_zero h),Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,P_sq,Matrix.mul_assoc,Q_P,Matrix.mul_zero,smul_zero,add_zero]

theorem A_mixed_Q (h : Mixed i j a) (z : ℝ) :
    (A i j z * Q).trace = 2/z := by
  rw [trace_Q,A_mixed_P h,A_mixed h,trace_add,trace_smul,trace_smul,trace_sub,
    trace_sub,trace_four,D_trace,trace_smul,P_trace]
  simp only [smul_eq_mul]
  ring

theorem mixed_dual (h : Mixed i j a) (x y : ℝ) :
    (block i j * R x y * test i j * R x y).trace = 4*(x:ℂ)*y := by
  have hc : test i j * P = Q * test i j := by
    rw [test_distinct (mixed_ne h),Matrix.smul_mul,Matrix.mul_smul,mixed_exchange h]
  rw [dual_exchange hc,test_distinct (mixed_ne h),Matrix.mul_smul,← pow_two,
    mixed_block_square h,trace_smul,trace_smul,trace_sub,trace_four,D_trace]
  simp only [smul_eq_mul]
  ring

theorem mixed_certified (h : Mixed i j a) {z : ℝ} (hz : 0 < z) :
    Certified (block i j) (test i j) (A i j z) (pValue i j z) (qValue i j z) (payout i j) := by
  have he : (A i j z + block i j).PosSemidef ∧ (A i j z - block i j).PosSemidef := by
    rw [mixed_A i j (mixed_ne h) (mixed_zero h)]
    exact weighted_both (block_adj i j) (mixed_exchange h) hz
  refine ⟨he.1,he.2,?_,?_,?_⟩
  · rw [A_mixed_P h,trace_smul,P_trace,pValue,if_neg (mixed_ne h),if_pos (mixed_zero h)]
    simp
  · rw [A_mixed_Q h,qValue,if_neg (mixed_ne h),if_pos (mixed_zero h)]
    push_cast
    rw [div_div, mul_comm]
  · intro x y
    rw [mixed_dual h,payout,if_neg (mixed_ne h),if_pos (mixed_zero h)]
    push_cast
    rfl

end Bell

#print axioms Bell.mixed_compression
#print axioms Bell.A_mixed
#print axioms Bell.A_mixed_P
#print axioms Bell.A_mixed_Q
#print axioms Bell.mixed_dual
#print axioms Bell.mixed_certified
