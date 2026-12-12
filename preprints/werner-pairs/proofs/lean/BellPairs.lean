import BellCore

/-! # Basis pairs and the primal and dual quantities -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

abbrev block (i j : Fin 4) := B (basis i) (basis j)
abbrev scalar (i j : Fin 4) := delta (basis i) (basis j)
abbrev test (i j : Fin 4) := C (basis i) (basis j)
abbrev walk (i j : Fin 4) := W (basis i) (basis j)

def candidate (i j : Fin 4) (z : ℝ) (T : Op) (c : ℂ) : Op :=
  if i = j then (1/2:ℂ) • ((3:ℂ) • (1:Op) - c • T)
  else if i = 0 ∨ j = 0 then (2*z:ℂ) • P + (1/(2*z):ℂ) • (Q * T^2 * Q)
  else (1/2:ℂ) • T^2

def A (i j : Fin 4) (z : ℝ) : Op := candidate i j z (block i j) (scalar i j)

def pValue (i j : Fin 4) (z : ℝ) : ℝ :=
  if i = j then if i = 0 then 3 else 1
  else if i = 0 ∨ j = 0 then 2*z else 0

def qValue (i j : Fin 4) (z : ℝ) : ℝ :=
  if i = j then if i = 0 then 1 else 5/3
  else if i = 0 ∨ j = 0 then 2/(3*z) else 4/3

def payout (i j : Fin 4) (x y : ℝ) : ℝ :=
  if i = j then if i = 0 then 3*x^2 + 3*y^2 else x^2 + 5*y^2
  else if i = 0 ∨ j = 0 then 4*x*y else 4*y^2

def Certified (T G M : Op) (p q : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (M + T).PosSemidef ∧ (M - T).PosSemidef ∧
  (M * P).trace = (p:ℂ) ∧ (M * Q).trace / 3 = (q:ℂ) ∧
  ∀ x y : ℝ, (T * R x y * G * R x y).trace = (f x y:ℂ)

theorem basic_A (i : Fin 4) (z : ℝ) :
    A i i z = (1/2:ℂ) • ((3:ℂ) • (1:Op) - scalar i i • block i i) := by
  simp [A,candidate]

theorem axial_A (a b : Fin 3) (h : a ≠ b) (z : ℝ) :
    A a.succ b.succ z = (1/2:ℂ) • (block a.succ b.succ)^2 := by
  simp [A,candidate,h]

theorem mixed_A (i j : Fin 4) (h : i ≠ j) (he : i = 0 ∨ j = 0) (z : ℝ) :
    A i j z = (2*z:ℂ) • P + (1/(2*z):ℂ) • (Q * (block i j)^2 * Q) := by
  simp [A,candidate,h,he]

theorem scalar_table (i j : Fin 4) :
    scalar i j = if i=j then if i = 0 then 1 else -1 else 0 := by
  rw [scalar,delta_formula]
  fin_cases i <;> fin_cases j <;> norm_num [QProduct,basis,Pi.single_apply,Fin.ext_iff]

theorem block_eq (i j : Fin 4) :
    block i j = walk i j + (walk i j)ᴴ - scalar i j • (1:Op) := by
  rw [walk,expansion,add_sub_cancel_right]

theorem block_unitary (i j : Fin 4) : (walk i j)ᴴ * walk i j = 1 :=
  W_unitary (basis_unit i) (basis_unit j)

theorem block_unitary_right (i j : Fin 4) : walk i j * (walk i j)ᴴ = 1 :=
  mul_eq_one_comm.mp (block_unitary i j)

theorem block_adj (i j : Fin 4) : (block i j)ᴴ = block i j :=
  B_adj _ _

theorem block_distinct {i j : Fin 4} (h : i ≠ j) :
    block i j = walk i j + (walk i j)ᴴ := by
  rw [block_eq,scalar_table,if_neg h,zero_smul,sub_zero]

theorem test_distinct {i j : Fin 4} (h : i ≠ j) :
    test i j = (1/2:ℂ) • block i j := by
  change (1/2:ℂ) • (block i j + scalar i j • (1:Op)) = _
  rw [scalar_table,if_neg h,zero_smul,add_zero]

end Bell

#print axioms Bell.basic_A
#print axioms Bell.axial_A
#print axioms Bell.mixed_A
#print axioms Bell.scalar_table
#print axioms Bell.block_eq
#print axioms Bell.block_unitary
#print axioms Bell.block_unitary_right
#print axioms Bell.block_adj
#print axioms Bell.block_distinct
#print axioms Bell.test_distinct
