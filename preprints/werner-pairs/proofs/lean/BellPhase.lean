import BellDual
import Mathlib.Tactic.LinearCombination

/-! # Exact word counts and the ordinary Pauli product phase -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem N_sub_M (n : ℕ) : (N n:ℝ) - M n = (-1:ℝ)^n := by
  induction n with
  | zero => simp [N_zero,M_zero]
  | succ n ih =>
    rw [N_succ,M_succ,pow_succ,← ih]
    push_cast
    ring

theorem N_closed (n : ℕ) : (N n:ℝ) = (3^n + 3*(-1)^n)/4 := by
  have he : (N n:ℝ) + 3*M n = 3^n := by exact_mod_cast N_total n
  rw [← he,← N_sub_M]
  ring

theorem M_closed (n : ℕ) : (M n:ℝ) = (3^n - (-1)^n)/4 := by
  have he : (N n:ℝ) + 3*M n = 3^n := by exact_mod_cast N_total n
  rw [← he,← N_sub_M]
  ring

def eta (n : ℕ) : ℂ := if n%2 = 0 then 1 else Complex.I

def epsilon (n : ℕ) : ℝ := (-1)^((n+1)/2)

theorem eta_ne_zero (n : ℕ) : eta n ≠ 0 := by
  unfold eta
  split
  · exact one_ne_zero
  · exact Complex.I_ne_zero

theorem eta_add_two (n : ℕ) : eta (n+2) = eta n := by
  rw [eta,eta,show (n+2)%2 = n%2 by omega]

theorem epsilon_add_two (n : ℕ) : epsilon (n+2) = -epsilon n := by
  rw [epsilon,epsilon,show (n+2+1)/2 = (n+1)/2+1 by omega,pow_succ,mul_neg_one]

theorem epsilon_sign (n : ℕ) : epsilon n = 1 ∨ epsilon n = -1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [epsilon]
  | one => simp [epsilon]
  | more n ih _ =>
    rw [epsilon_add_two]
    rcases ih with he|he <;> simp [he]

theorem phase_identity (n : ℕ) : (epsilon n:ℂ) * Complex.I^n * eta n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [epsilon,eta]
  | one => norm_num [epsilon,eta,Complex.I_mul_I]
  | more n ih _ =>
    rw [epsilon_add_two,eta_add_two,pow_add,Complex.I_sq,Complex.ofReal_neg]
    simpa using ih

theorem phase_div (n : ℕ) (z : ℂ) : (epsilon n:ℂ) * (Complex.I^n * z / 2) = z / (2*eta n) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) (eta_ne_zero n))]
  calc
    _ = ((epsilon n:ℂ) * Complex.I^n * eta n) * z := by ring
    _ = z := by rw [phase_identity,one_mul]

theorem phase_product {n : ℕ} (f : Fin n → Small) :
    (List.ofFn (fun i => Complex.I • f i)).prod = Complex.I^n • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f:=f),List.prod_cons,List.prod_cons,
      ih (fun i => f i.succ),Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']

end Bell

#print axioms Bell.N_sub_M
#print axioms Bell.N_closed
#print axioms Bell.M_closed
#print axioms Bell.eta_ne_zero
#print axioms Bell.eta_add_two
#print axioms Bell.epsilon_add_two
#print axioms Bell.epsilon_sign
#print axioms Bell.phase_identity
#print axioms Bell.phase_div
#print axioms Bell.phase_product
