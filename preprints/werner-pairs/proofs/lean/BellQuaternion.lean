import BellData

/-! # Multiplication, unitarity and finite products of the Pauli quaternions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {s t : Coord}

set_option maxHeartbeats 800000 in
theorem U_mul (s t : Coord) : U s * U t = U (QProduct s t) := by
  rw [U_matrix,U_matrix,U_matrix]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,QProduct] <;> ring

theorem normSq_QProduct (s t : Coord) :
    normSq (QProduct s t) = normSq s * normSq t := by
  simp [normSq,Fin.sum_univ_four,QProduct]
  ring

theorem unit_QProduct (hs : UnitCoord s) (ht : UnitCoord t) : UnitCoord (QProduct s t) := by
  unfold UnitCoord at *
  rw [normSq_QProduct,hs,ht,one_mul]

theorem U_trace (s : Coord) : (U s).trace = 2*(s 0:ℂ) := by
  rw [U_matrix]
  simp [trace,Fin.sum_univ_two]
  ring

theorem U_adj_mul (s : Coord) : (U s)ᴴ * U s = (normSq s:ℂ) • (1:Small) := by
  rw [U_matrix]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,normSq,Fin.sum_univ_four,pow_two] <;> ring

theorem U_unitary (hs : UnitCoord s) : (U s)ᴴ * U s = 1 := by
  rw [U_adj_mul,show normSq s = 1 from hs,Complex.ofReal_one,one_smul]

theorem U_zero : U (basis 0) = 1 := by
  simp [U,basis]

theorem U_succ (a : Fin 3) : U (basis a.succ) = Complex.I • sigma a := by
  fin_cases a <;> simp [U,basis,Pi.single_apply,Fin.sum_univ_three]

theorem sigma_U (a : Fin 3) : sigma a = (-Complex.I) • U (basis a.succ) := by
  rw [U_succ,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem sigma_adj (a : Fin 3) : (sigma a)ᴴ = sigma a := by
  apply Matrix.ext
  intro i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [sigma,X,Y,Z]

theorem U_list (l : List Coord) : (l.map U).prod = U (l.foldr QProduct (basis 0)) := by
  induction l with
  | nil => simp [U_zero]
  | cons s l ih => simp [ih,U_mul]

theorem unit_list (l : List Coord) (h : ∀ u ∈ l, UnitCoord u) :
    UnitCoord (l.foldr QProduct (basis 0)) := by
  induction l with
  | nil => exact basis_unit 0
  | cons s l ih =>
    exact unit_QProduct (h _ (by simp)) (ih (fun u hu => h _ (by simp [hu])))

end Bell

#print axioms Bell.U_mul
#print axioms Bell.normSq_QProduct
#print axioms Bell.unit_QProduct
#print axioms Bell.U_trace
#print axioms Bell.U_adj_mul
#print axioms Bell.U_unitary
#print axioms Bell.U_zero
#print axioms Bell.U_succ
#print axioms Bell.sigma_U
#print axioms Bell.sigma_adj
#print axioms Bell.U_list
#print axioms Bell.unit_list
