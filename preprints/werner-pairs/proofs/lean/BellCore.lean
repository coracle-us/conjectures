import BellTraces

/-! # The Hermitian part of a unitary and the two semidefinite bounds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem expansion (s t : Coord) : W s t + (W s t)ᴴ = B s t + delta s t • (1:Op) := by
  have he := resolution (W s t + (W s t)ᴴ)
  rw [Fintype.sum_prod_type] at he
  change (∑ a, ∑ b, readout s t (tau a) (tau b) • (tau a ⊗ₖ tau b)) = _ at he
  have hj (a : Small) :
      (∑ b, readout s t a (tau b) • (a ⊗ₖ tau b)) =
      readout s t a 1 • (a ⊗ₖ 1) + ∑ b, readout s t a (sigma b) • (a ⊗ₖ sigma b) :=
    Fin.sum_univ_succ _
  rw [Fin.sum_univ_succ] at he
  simp only [hj,tau_zero,tau_succ,readout_identity,readout_left,readout_right,readout_pair,
    zero_smul,sum_const_zero,zero_add,add_zero,one_kronecker_one,mul_smul,← Finset.smul_sum] at he
  apply_fun (fun T : Op => (1/4:ℂ) • T) at he
  unfold B
  rw [← smul_add,smul_smul,smul_smul,show (1/4:ℂ)*4 = 1 by norm_num,one_smul,
    one_smul,add_comm (delta s t • (1:Op))] at he
  exact he.symm

theorem C_hermitian_part (s t : Coord) : C s t = (1/2:ℂ) • (W s t + (W s t)ᴴ) := by
  rw [expansion,C]

theorem C_adj (s t : Coord) : (C s t)ᴴ = C s t := by
  rw [C_hermitian_part]
  simp [add_comm]

theorem B_adj (s t : Coord) : (B s t)ᴴ = B s t := by
  have he := congrArg Matrix.conjTranspose (expansion s t)
  rw [conjTranspose_add,conjTranspose_add,conjTranspose_smul,delta_real,conjTranspose_one,
    conjTranspose_conjTranspose,add_comm (W s t)ᴴ,expansion] at he
  exact (add_right_cancel he).symm

theorem core {s t : Coord} (hs : UnitCoord s) (ht : UnitCoord t) :
    (1 + C s t).PosSemidef ∧ (1 - C s t).PosSemidef := by
  rw [C_hermitian_part]
  have hp : (0:ℂ) ≤ 1/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl]
    apply Complex.nonneg_iff.mpr
    norm_num
  constructor
  · have hh := (Matrix.posSemidef_conjTranspose_mul_self (1 + W s t)).smul hp
    rw [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,W_unitary hs ht] at hh
    convert hh using 1
    module
  · have hh := (Matrix.posSemidef_conjTranspose_mul_self (1 - W s t)).smul hp
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,W_unitary hs ht] at hh
    convert hh using 1
    module

end Bell

#print axioms Bell.expansion
#print axioms Bell.C_hermitian_part
#print axioms Bell.C_adj
#print axioms Bell.B_adj
#print axioms Bell.core
