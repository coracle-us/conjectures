import BellQuaternion
import Mathlib.Tactic.Module

/-! # Swap contractions and the singlet-triplet projections -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem swap_eq (i j : Site) : i.swap = j ↔ j.swap = i := by
  constructor <;> rintro rfl <;> simp

theorem F_adj : Fᴴ = F := by
  apply Matrix.ext
  intro i j
  simp [F,swap_eq j i]

theorem F_mul (T : Op) (i j : Site) : (F*T) i j = T i.swap j := by
  simp [F,Matrix.mul_apply]

theorem mul_F (T : Op) (i j : Site) : (T*F) i j = T i j.swap := by
  simp [F,Matrix.mul_apply,fun i => swap_eq i j]

theorem F_sq : F * F = 1 := by
  apply Matrix.ext
  intro i j
  rw [F_mul]
  simp [F,Matrix.one_apply]

theorem swap_trace (S T : Small) : ((S ⊗ₖ T) * F).trace = (S*T).trace := by
  simp only [trace,diag_apply,mul_F,Fintype.sum_prod_type,Prod.swap_prod_mk,kronecker_apply]
  simp only [Matrix.mul_apply]

theorem W_trace (s t : Coord) (S T : Small) :
    ((S ⊗ₖ T) * W s t).trace = (S * U s * T * U t).trace := by
  rw [W,← Matrix.mul_assoc,← mul_kronecker_mul,swap_trace,← Matrix.mul_assoc]

theorem W_unitary {s t : Coord} (hs : UnitCoord s) (ht : UnitCoord t) :
    (W s t)ᴴ * W s t = 1 := by
  rw [W,conjTranspose_mul,conjTranspose_kronecker,F_adj,← Matrix.mul_assoc,
    Matrix.mul_assoc F,← mul_kronecker_mul,U_unitary hs,U_unitary ht,one_kronecker_one,
    Matrix.mul_one,F_sq]

theorem F_trace : F.trace = 2 := by
  have h := swap_trace 1 1
  rw [one_kronecker_one,Matrix.one_mul,Matrix.one_mul] at h
  rw [h]
  norm_num

theorem P_adj : Pᴴ = P := by
  simp [P,F_adj]

theorem Q_adj : Qᴴ = Q := by
  simp [Q,P_adj]

theorem P_sq : P * P = P := by
  rw [P,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,F_sq,
    Matrix.mul_one]
  module

theorem P_Q : P * Q = 0 := by
  rw [Q,Matrix.mul_sub,Matrix.mul_one,P_sq,sub_self]

theorem Q_P : Q * P = 0 := by
  rw [Q,Matrix.sub_mul,Matrix.one_mul,P_sq,sub_self]

theorem Q_sq : Q * Q = Q := by
  conv_lhs => lhs; rw [Q]
  rw [Matrix.sub_mul,Matrix.one_mul,P_Q,sub_zero]

theorem P_trace : P.trace = 1 := by
  rw [P,trace_smul,trace_sub,F_trace]
  norm_num [Site]

theorem Q_trace : Q.trace = 3 := by
  rw [Q,trace_sub,P_trace]
  norm_num [Site]

end Bell

#print axioms Bell.swap_eq
#print axioms Bell.F_adj
#print axioms Bell.F_mul
#print axioms Bell.mul_F
#print axioms Bell.F_sq
#print axioms Bell.swap_trace
#print axioms Bell.W_trace
#print axioms Bell.W_unitary
#print axioms Bell.F_trace
#print axioms Bell.P_adj
#print axioms Bell.Q_adj
#print axioms Bell.P_sq
#print axioms Bell.P_Q
#print axioms Bell.Q_P
#print axioms Bell.Q_sq
#print axioms Bell.P_trace
#print axioms Bell.Q_trace
