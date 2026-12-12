import BellAxis

/-! # Primal and dual trace reductions on the two swap sectors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem real_nonneg {x : ℝ} (h : 0 ≤ x) : (0:ℂ) ≤ x := by
  exact Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem trace_four : (1:Op).trace = 4 := by
  norm_num [Site]

theorem trace_Q (T : Op) : (T * Q).trace = T.trace - (T * P).trace := by
  rw [Q,Matrix.mul_sub,Matrix.mul_one,trace_sub]

theorem R_mul (x y u v : ℝ) : R x y * R u v = R (x*u) (y*v) := by
  simp only [R,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,P_sq,P_Q,
    Q_sq,Q_P,smul_zero,zero_add,add_zero,smul_smul]
  rw [mul_comm u x,mul_comm v y]

theorem R_same (x : ℝ) : R x x = x • (1:Op) := by
  rw [R,← smul_add,Q,add_sub_cancel]

theorem R_sq (x y : ℝ) : R x y * R x y = R (x^2) (y^2) := by
  rw [R_mul,pow_two,pow_two]

theorem R_trace (M : Op) (x y : ℝ) :
    (M * R x y).trace = (x:ℂ) * (M * P).trace + (y:ℂ) * (M * Q).trace := by
  rw [R,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
    Complex.real_smul,Complex.real_smul]

theorem R_commute {G : Op} (hc : G * P = P * G) (x y : ℝ) : R x y * G = G * R x y := by
  have hc' : G * Q = Q * G := by
    rw [Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hc]
  rw [R,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,hc,hc']

theorem R_exchange {G : Op} (hc : G * P = Q * G) (x y : ℝ) : R x y * G = G * R y x := by
  have hc' : G * Q = P * G := by
    rw [Q,Matrix.mul_sub,Matrix.mul_one,hc,Q,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]
  rw [R,R,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,hc,hc',add_comm]

theorem dual_commute {T G M : Op} (h : T * G = M) (hc : G * P = P * G) (x y : ℝ) :
    (T * R x y * G * R x y).trace =
    (x:ℂ)^2 * (M * P).trace + (y:ℂ)^2 * (M * Q).trace := by
  rw [Matrix.mul_assoc T,R_commute hc,← Matrix.mul_assoc,h,Matrix.mul_assoc,R_sq,R_trace,
    Complex.ofReal_pow,Complex.ofReal_pow]

theorem dual_exchange {T G : Op} (hc : G * P = Q * G) (x y : ℝ) :
    (T * R x y * G * R x y).trace = (x:ℂ) * y * (T * G).trace := by
  rw [Matrix.mul_assoc T,R_exchange hc,← Matrix.mul_assoc,Matrix.mul_assoc,R_mul,
    mul_comm y x,R_same,Matrix.mul_smul,Matrix.mul_one,trace_smul,Complex.real_smul,
    Complex.ofReal_mul]

end Bell

#print axioms Bell.real_nonneg
#print axioms Bell.trace_four
#print axioms Bell.trace_Q
#print axioms Bell.R_mul
#print axioms Bell.R_same
#print axioms Bell.R_sq
#print axioms Bell.R_trace
#print axioms Bell.R_commute
#print axioms Bell.R_exchange
#print axioms Bell.dual_commute
#print axioms Bell.dual_exchange
