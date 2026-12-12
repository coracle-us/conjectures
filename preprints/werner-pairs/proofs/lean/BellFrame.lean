import BellData

/-! # Pauli tensor resolution on all two-qubit matrices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def tau : Fin 4 → Small := Fin.cases 1 sigma
def tensor (k : Fin 4 × Fin 4) : Op := tau k.1 ⊗ₖ tau k.2

theorem tau_zero : tau 0 = 1 := rfl
theorem tau_succ (a : Fin 3) : tau a.succ = sigma a := rfl

theorem tau_kernel (i j x y : Fin 2) :
    ∑ a, tau a i j * tau a x y = if y = i ∧ x = j then 2 else 0 := by
  rw [Fin.sum_univ_succ]
  simp only [tau_zero,tau_succ,Fin.sum_univ_three,show sigma 0 = X from rfl,
    show sigma 1 = Y from rfl,show sigma 2 = Z from rfl]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [X,Y,Z,Complex.I_mul_I]

theorem tensor_kernel (i j x y : Site) :
    ∑ k, tensor k i j * tensor k x y = if y = i ∧ x = j then 4 else 0 := by
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  rcases x with ⟨x,x'⟩
  rcases y with ⟨y,y'⟩
  rw [Fintype.sum_prod_type]
  have he (a b : Fin 4) :
      tensor (a,b) (i,i') (j,j') * tensor (a,b) (x,x') (y,y') =
      tau a i j * tau a x y * (tau b i' j' * tau b x' y') := by
    simp only [tensor,kronecker_apply]
    ring
  simp only [he,← Finset.mul_sum,← Finset.sum_mul,tau_kernel,Prod.mk.injEq]
  by_cases h₁ : y=i <;> by_cases h₂ : y'=i' <;>
    by_cases h₃ : x=j <;> by_cases h₄ : x'=j' <;> norm_num [h₁,h₂,h₃,h₄]

theorem resolution (T : Op) :
    ∑ k, (tensor k * T).trace • tensor k = (4:ℂ) • T := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag_apply,Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have step (x y : Site) :
      ∑ k, tensor k x y * T y x * tensor k i j = (if y = i ∧ x = j then 4 else 0) * T y x := by
    rw [← tensor_kernel,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
  simp [step,ite_and,ite_mul]

end Bell

#print axioms Bell.tau_zero
#print axioms Bell.tau_succ
#print axioms Bell.tau_kernel
#print axioms Bell.tensor_kernel
#print axioms Bell.resolution
