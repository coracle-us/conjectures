import BellSwap
import BellFrame

/-! # Real Pauli pair coefficients and cancellation of one-body terms -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem delta_formula (s t : Coord) : delta s t = (QProduct s t 0:ℂ) := by
  rw [delta,U_mul,U_trace]
  ring

theorem delta_real (s t : Coord) : star (delta s t) = delta s t := by
  rw [delta_formula,Complex.star_def,Complex.conj_ofReal]

theorem coeff_formula (s t : Coord) (a b : Fin 3) :
    coeff s t a b = -(QProduct (QProduct (QProduct (basis a.succ) s) (basis b.succ)) t 0:ℂ) := by
  rw [coeff,sigma_U a,sigma_U b,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,U_mul,U_mul,U_mul,trace_smul,trace_smul,U_trace]
  simp only [smul_eq_mul,← mul_assoc,neg_mul_neg,Complex.I_mul_I]
  ring

theorem coeff_real (s t : Coord) (a b : Fin 3) :
    star (coeff s t a b) = coeff s t a b := by
  rw [coeff_formula,star_neg,Complex.star_def,Complex.conj_ofReal]

def readout (s t : Coord) (S T : Small) : ℂ :=
  ((S ⊗ₖ T) * (W s t + (W s t)ᴴ)).trace

theorem readout_conj (s t : Coord) {S T : Small} (hS : Sᴴ = S) (hT : Tᴴ = T) :
    readout s t S T = (S * U s * T * U t).trace + star (S * U s * T * U t).trace := by
  rw [readout,Matrix.mul_add,trace_add,← W_trace,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_kronecker,hS,hT,trace_mul_comm (W s t)ᴴ]

theorem readout_identity (s t : Coord) : readout s t 1 1 = 4 * delta s t := by
  rw [readout_conj _ _ conjTranspose_one conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    U_mul,U_trace,delta_formula]
  simp
  ring

theorem readout_left (s t : Coord) (a : Fin 3) : readout s t (sigma a) 1 = 0 := by
  rw [readout_conj _ _ (sigma_adj _) conjTranspose_one, Matrix.mul_one,sigma_U,
    Matrix.smul_mul,Matrix.smul_mul,U_mul,U_mul,trace_smul,U_trace]
  simp

theorem readout_right (s t : Coord) (b : Fin 3) : readout s t 1 (sigma b) = 0 := by
  rw [readout_conj _ _ conjTranspose_one (sigma_adj _),Matrix.one_mul,sigma_U,
    Matrix.mul_smul,Matrix.smul_mul,U_mul,U_mul,trace_smul,U_trace]
  simp

theorem readout_pair (s t : Coord) (a b : Fin 3) :
    readout s t (sigma a) (sigma b) = 4 * coeff s t a b := by
  have he : (sigma a * U s * sigma b * U t).trace = 2 * coeff s t a b := by
    unfold coeff
    ring
  rw [readout_conj _ _ (sigma_adj _) (sigma_adj _),he,star_mul,coeff_real,star_ofNat]
  ring

end Bell

#print axioms Bell.delta_formula
#print axioms Bell.delta_real
#print axioms Bell.coeff_formula
#print axioms Bell.coeff_real
#print axioms Bell.readout_conj
#print axioms Bell.readout_identity
#print axioms Bell.readout_left
#print axioms Bell.readout_right
#print axioms Bell.readout_pair
