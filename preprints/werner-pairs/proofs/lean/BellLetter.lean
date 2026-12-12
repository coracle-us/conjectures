import BellSigns

/-! # Signed multiplication by one Pauli quaternion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem U_injective : Function.Injective U := by
  intro s t he
  rw [U_matrix,U_matrix] at he
  have h₁ := congrArg (fun M : Small => M 0 0) he
  have h₂ := congrArg (fun M : Small => M 0 1) he
  have ha := congrArg Complex.re h₁
  have hb := congrArg Complex.im h₂
  have hc := congrArg Complex.re h₂
  have hd := congrArg Complex.im h₁
  simp at ha hb hc hd
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

def step (a : Fin 3) : Fin 4 → Fin 4 :=
  Fin.cases a.succ (fun b => if a=b then 0 else (other a b).succ)

def letterSign (a : Fin 3) : Fin 4 → ℝ :=
  Fin.cases 1 (fun b => if a=b then -1 else -(phase a b).im)

theorem step_zero (a : Fin 3) : step a 0 = a.succ := rfl

theorem step_succ (a b : Fin 3) :
    step a b.succ = if a=b then 0 else (other a b).succ := rfl

theorem phase_units {a b : Fin 3} (h : a ≠ b) :
    phase a b = Complex.I ∨ phase a b = -Complex.I := by
  fin_cases a <;> fin_cases b <;> first
    | exact (h rfl).elim
    | simp [phase]

theorem letter_units (a : Fin 3) (i : Fin 4) :
    letterSign a i = 1 ∨ letterSign a i = -1 := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ b =>
    by_cases h : a=b
    · simp [letterSign,h]
    · rcases phase_units h with he|he <;> simp [letterSign,h,he]

theorem U_step (a : Fin 3) (i : Fin 4) :
    U (basis a.succ) * U (basis i) = (letterSign a i:ℂ) • U (basis (step a i)) := by
  cases i using Fin.cases with
  | zero => simp [step_zero,letterSign,U_zero]
  | succ b =>
    rw [U_succ,U_succ,step_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I]
    by_cases h : a=b
    · subst b
      simp [sigma_sq,letterSign,U_zero]
    · rw [if_neg h,cross_phase h,U_succ,smul_smul,smul_smul]
      rcases phase_units h with he|he <;> simp [letterSign,h,he]

theorem QProduct_step (a : Fin 3) (i : Fin 4) (s : ℝ) :
    QProduct (basis a.succ) (s • basis i) = (letterSign a i*s) • basis (step a i) := by
  apply U_injective
  rw [← U_mul,U_scale,U_scale,Matrix.mul_smul,U_step,smul_smul,Complex.ofReal_mul,mul_comm]

end Bell

#print axioms Bell.U_injective
#print axioms Bell.step_zero
#print axioms Bell.step_succ
#print axioms Bell.phase_units
#print axioms Bell.letter_units
#print axioms Bell.U_step
#print axioms Bell.QProduct_step
