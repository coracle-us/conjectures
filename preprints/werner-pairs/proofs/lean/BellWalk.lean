import BellValues

/-! # Squaring the swap unitary for unequal basis indices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def other : Fin 3 → Fin 3 → Fin 3 :=
  ![![0,2,1],![2,1,0],![1,0,2]]

def phase : Fin 3 → Fin 3 → ℂ :=
  ![![0,Complex.I,-Complex.I],![-Complex.I,0,Complex.I],![Complex.I,-Complex.I,0]]

theorem cross_phase {a b : Fin 3} (h : a ≠ b) :
    sigma a * sigma b = phase a b • sigma (other a b) := by
  fin_cases a <;> fin_cases b <;> first
    | exact (h rfl).elim
    | apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [phase,other] <;>
        simp only [show sigma 2 = Z from rfl] <;>
        norm_num [sigma,X,Y,Z,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem phase_sign {a b : Fin 3} (h : a ≠ b) : phase a b * phase b a = 1 := by
  fin_cases a <;> fin_cases b <;> first
    | exact (h rfl).elim
    | simp [phase,Complex.I_mul_I]

theorem other_symm : ∀ a b, other a b = other b a := by decide

theorem walk_square (i j : Fin 4) :
    walk i j * walk i j = (U (basis i) * U (basis j)) ⊗ₖ (U (basis j) * U (basis i)) := by
  rw [walk,W,Matrix.mul_assoc,← Matrix.mul_assoc F,F_tensor,Matrix.mul_assoc _ F F,F_sq,
    Matrix.mul_one,← mul_kronecker_mul]

theorem axis_walk_square {a b : Fin 3} (h : a ≠ b) :
    walk a.succ b.succ * walk a.succ b.succ = D (other a b) := by
  rw [walk_square,U_succ,U_succ,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,cross_phase h,cross_phase h.symm,other_symm b a]
  simp only [smul_kronecker,kronecker_smul,D,smul_smul]
  have he : Complex.I * (Complex.I * phase b a) * (Complex.I * (Complex.I * phase a b)) = 1 := by
    calc
      _ = Complex.I ^ 2 * Complex.I ^ 2 * (phase a b * phase b a) := by ring
      _ = 1 := by rw [Complex.I_sq,phase_sign h]; norm_num
  rw [he,one_smul]

theorem mixed_square_left (a : Fin 3) : walk 0 a.succ * walk 0 a.succ = -(D a) := by
  rw [walk_square,U_zero,Matrix.one_mul,Matrix.mul_one,U_succ,smul_kronecker,
    kronecker_smul,smul_smul,Complex.I_mul_I,neg_one_smul,D]

theorem mixed_square_right (a : Fin 3) : walk a.succ 0 * walk a.succ 0 = -(D a) := by
  rw [walk_square,U_zero,Matrix.one_mul,Matrix.mul_one,U_succ,smul_kronecker,
    kronecker_smul,smul_smul,Complex.I_mul_I,neg_one_smul,D]

theorem block_square {i j : Fin 4} (h : i ≠ j) {L : Op}
    (he : walk i j * walk i j = L) (hl : Lᴴ = L) :
    (block i j)^2 = (2:ℂ) • (1 + L) := by
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hl] at hh
  rw [pow_two,block_distinct h,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    block_unitary,block_unitary_right,he,hh]
  module

theorem block_support {i j : Fin 4} (h : i ≠ j) {L : Op}
    (he : walk i j * walk i j = L) (hl : Lᴴ = L) :
    L * block i j = block i j := by
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hl] at hh
  rw [block_distinct h,Matrix.mul_add,← hh,Matrix.mul_assoc,block_unitary,
    Matrix.mul_one,hh,← he,Matrix.mul_assoc,block_unitary_right,Matrix.mul_one,add_comm]

end Bell

#print axioms Bell.cross_phase
#print axioms Bell.phase_sign
#print axioms Bell.other_symm
#print axioms Bell.walk_square
#print axioms Bell.axis_walk_square
#print axioms Bell.mixed_square_left
#print axioms Bell.mixed_square_right
#print axioms Bell.block_square
#print axioms Bell.block_support
