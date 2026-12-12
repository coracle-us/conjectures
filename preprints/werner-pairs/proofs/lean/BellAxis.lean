import BellPairs

/-! # Correlated Pauli axes and the antisymmetric line -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def D (a : Fin 3) : Op := sigma a ⊗ₖ sigma a

theorem sigma_trace (a : Fin 3) : (sigma a).trace = 0 := by
  fin_cases a <;> simp [sigma,X,Y,Z,trace,Fin.sum_univ_two]

theorem sigma_sq (a : Fin 3) : sigma a * sigma a = 1 := by
  have hu := U_unitary (basis_unit a.succ)
  rw [U_succ,conjTranspose_smul,sigma_adj,Complex.star_def,Complex.conj_I,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hu
  exact hu

theorem sigma_det (a : Fin 3) : (sigma a).det = -1 := by
  fin_cases a <;> simp [sigma,X,Y,Z,det_fin_two,Complex.I_mul_I]

theorem sigma_orthogonal (a b : Fin 3) :
    (sigma a * sigma b).trace = if a=b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [sigma,X,Y,Z,trace,Fin.sum_univ_two,Matrix.mul_apply,Complex.I_mul_I]

theorem D_adj (a : Fin 3) : (D a)ᴴ = D a := by
  rw [D,conjTranspose_kronecker,sigma_adj]

theorem D_trace (a : Fin 3) : (D a).trace = 0 := by
  rw [D,trace_kronecker,sigma_trace,mul_zero]

theorem D_sq (a : Fin 3) : D a * D a = 1 := by
  rw [D,← mul_kronecker_mul,sigma_sq,one_kronecker_one]

theorem determinant_line (S : Small) : (S ⊗ₖ S) * P = S.det • P := by
  rw [P,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,det_fin_two]
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨x,y⟩
  simp only [Matrix.smul_apply,Matrix.sub_apply,mul_F,kronecker_apply,smul_eq_mul,
    Prod.swap_prod_mk]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [F] <;> ring

theorem D_P (a : Fin 3) : D a * P = -P := by
  rw [D,determinant_line,sigma_det,neg_one_smul]

theorem P_D (a : Fin 3) : P * D a = -P := by
  have he := congrArg Matrix.conjTranspose (D_P a)
  rwa [conjTranspose_mul,D_adj,P_adj,conjTranspose_neg,P_adj] at he

theorem D_sum : ∑ a, D a = (2:ℂ) • F - 1 := by
  have hu := block_eq 0 0
  have he : block 0 0 = ∑ a, D a := by
    simp [block,B,coeff,U_zero,sigma_orthogonal,D,ite_div,ite_smul]
  rw [he,scalar_table,walk,W,U_zero,one_kronecker_one,Matrix.one_mul,F_adj] at hu
  simp only [ite_true,one_smul] at hu
  rw [hu]
  module

theorem F_P : F * P = -P := by
  rw [P,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,F_sq]
  module

theorem P_F : P * F = -P := by
  rw [P,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,F_sq]
  module

theorem F_tensor (S T : Small) : F * (S ⊗ₖ T) = (T ⊗ₖ S) * F := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨x,y⟩
  rw [F_mul,mul_F]
  exact mul_comm _ _

end Bell

#print axioms Bell.sigma_trace
#print axioms Bell.sigma_sq
#print axioms Bell.sigma_det
#print axioms Bell.sigma_orthogonal
#print axioms Bell.D_adj
#print axioms Bell.D_trace
#print axioms Bell.D_sq
#print axioms Bell.determinant_line
#print axioms Bell.D_P
#print axioms Bell.P_D
#print axioms Bell.D_sum
#print axioms Bell.F_P
#print axioms Bell.P_F
#print axioms Bell.F_tensor
