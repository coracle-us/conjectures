import BellWalk

/-! # The six ordered pairs of distinct nonidentity Pauli axes -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {a b : Fin 3}

theorem succ_ne (h : a ≠ b) : a.succ ≠ b.succ := fun he => h (Fin.succ_inj.mp he)

theorem A_axis (h : a ≠ b) (z : ℝ) : A a.succ b.succ z = 1 + D (other a b) := by
  rw [axial_A _ _ h,block_square (succ_ne h) (axis_walk_square h) (D_adj _)]
  module

theorem A_axis_product (h : a ≠ b) (z : ℝ) :
    block a.succ b.succ * test a.succ b.succ = A a.succ b.succ z := by
  rw [test_distinct (succ_ne h),Matrix.mul_smul,axial_A _ _ h,pow_two]

theorem A_axis_support (h : a ≠ b) (z : ℝ) :
    A a.succ b.succ z * block a.succ b.succ = (2:ℂ) • block a.succ b.succ := by
  rw [A_axis h,Matrix.add_mul,Matrix.one_mul,
    block_support (succ_ne h) (axis_walk_square h) (D_adj _)]
  module

theorem A_axis_positive (h : a ≠ b) (z : ℝ) :
    (A a.succ b.succ z + block a.succ b.succ).PosSemidef ∧
    (A a.succ b.succ z - block a.succ b.succ).PosSemidef := by
  let i := a.succ
  let j := b.succ
  have he : (1 + test i j).PosSemidef ∧ (1 - test i j).PosSemidef :=
    core (basis_unit i) (basis_unit j)
  have hn : (0:ℂ) ≤ 1/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl]
    exact real_nonneg (by norm_num)
  have hh : (1/2:ℂ) • (block i j * block i j) = A i j z :=
    by rw [axial_A _ _ h,pow_two]
  have hp := (he.1.conjTranspose_mul_mul_same (block i j)).smul hn
  have hm := (he.2.conjTranspose_mul_mul_same (block i j)).smul hn
  rw [block_adj,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,A_axis_product h z,
    A_axis_support h,smul_add,hh] at hp
  rw [block_adj,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,A_axis_product h z,
    A_axis_support h,smul_sub,hh] at hm
  constructor
  · convert hp using 1
    module
  · convert hm using 1
    module

theorem axis_annihilate (h : a ≠ b) :
    block a.succ b.succ * P = 0 ∧ P * block a.succ b.succ = 0 := by
  have he : P * block a.succ b.succ = 0 := by
    have hh := congrArg (fun T => P*T) (block_support (succ_ne h) (axis_walk_square h) (D_adj _))
    change P * (D (other a b) * block a.succ b.succ) = _ at hh
    rw [← Matrix.mul_assoc,P_D,Matrix.neg_mul] at hh
    apply Matrix.ext
    intro i j
    exact neg_eq_self.mp (congrArg (fun T : Op => T i j) hh)
  refine ⟨?_,he⟩
  have hh := congrArg Matrix.conjTranspose he
  rwa [conjTranspose_mul,P_adj,block_adj,conjTranspose_zero] at hh

theorem axis_certified (h : a ≠ b) (z : ℝ) :
    Certified (block a.succ b.succ) (test a.succ b.succ) (A a.succ b.succ z)
      (pValue a.succ b.succ z) (qValue a.succ b.succ z) (payout a.succ b.succ) := by
  obtain ⟨hp,hm⟩ := A_axis_positive h z
  have hP : (A a.succ b.succ z * P).trace = 0 := by
    rw [A_axis h,Matrix.add_mul,Matrix.one_mul,D_P,add_neg_cancel,trace_zero]
  have hQ : (A a.succ b.succ z * Q).trace = 4 := by
    rw [trace_Q,hP,A_axis h,trace_add,trace_four,D_trace,add_zero,sub_zero]
  refine ⟨hp,hm,?_,?_,?_⟩
  · rw [hP]
    simp [pValue,h]
  · rw [hQ]
    simp [qValue,h]
  · intro x y
    obtain ⟨hl,hr⟩ := axis_annihilate h
    have hc : test a.succ b.succ * P = P * test a.succ b.succ := by
      rw [test_distinct (succ_ne h),Matrix.smul_mul,Matrix.mul_smul,hl,hr]
    rw [dual_commute (A_axis_product h z) hc,hP,hQ]
    simp [payout,h]
    ring

end Bell

#print axioms Bell.succ_ne
#print axioms Bell.A_axis
#print axioms Bell.A_axis_product
#print axioms Bell.A_axis_support
#print axioms Bell.A_axis_positive
#print axioms Bell.axis_annihilate
#print axioms Bell.axis_certified
