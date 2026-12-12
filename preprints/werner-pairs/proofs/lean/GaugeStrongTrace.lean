import GaugeStrongOrder
import Mathlib.Data.Matrix.Basis

/-! # Hermitian matrix representatives of real linear forms -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

variable {β : Type} [DecidableEq β]

def rawMatrix (f : Lab β →ₗ[ℝ] ℝ) : Lab β :=
  Matrix.of fun i j => (f (Matrix.single j i 1):ℂ) - Complex.I * f (Matrix.single j i Complex.I)

def representative (f : Lab β →ₗ[ℝ] ℝ) := herm (rawMatrix f)

theorem representative_herm (f : Lab β →ₗ[ℝ] ℝ) : (representative f).IsHermitian :=
  herm_self _

theorem raw_entry (f : Lab β →ₗ[ℝ] ℝ) (i j : β) (z : ℂ) :
    (z * rawMatrix f j i).re = f (Matrix.single i j z) := by
  have he : Matrix.single i j z =
      z.re • Matrix.single i j (1:ℂ) + z.im • Matrix.single i j Complex.I := by
    rw [Matrix.smul_single,Matrix.smul_single,← Matrix.single_add,
      Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul]
  simp [rawMatrix,Complex.mul_re,Complex.mul_im]

variable [Fintype β]

theorem raw_trace (f : Lab β →ₗ[ℝ] ℝ) (A : Lab β) :
    (A * rawMatrix f).trace.re = f A := by
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum,map_sum,raw_entry]

omit [DecidableEq β] in
theorem adjoint_trace {A : Lab β} (ha : A.IsHermitian) (T : Lab β) :
    (A*Tᴴ).trace.re = (A*T).trace.re := by
  have hh : (T*A)ᴴ = A*Tᴴ := by rw [conjTranspose_mul,ha.eq]
  rw [← hh,trace_conjTranspose,Complex.star_def,Complex.conj_re,trace_mul_comm]

theorem representative_trace (f : Lab β →ₗ[ℝ] ℝ) {A : Lab β} (ha : A.IsHermitian) :
    (A * representative f).trace.re = f A := by
  change (A * ((1/2:ℝ) • (rawMatrix f + (rawMatrix f)ᴴ))).trace.re = _
  rw [Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.add_re,adjoint_trace ha,raw_trace]
  ring

omit [DecidableEq β] in
theorem hermitian_trace {A : Lab β} (ha : A.IsHermitian) :
    (A.trace.re:ℂ) = A.trace :=
  Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,ha.eq])

omit [DecidableEq β] in
theorem product_trace {A H : Lab β} (ha : A.IsHermitian) (hh : H.IsHermitian) :
    ((A*H).trace.re:ℂ) = (A*H).trace :=
  Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,ha.eq,hh.eq,trace_mul_comm])

omit [DecidableEq β] in
theorem positive_by_trace {H : Lab β} (hh : H.IsHermitian)
    (ht : ∀ A : Lab β, A.PosSemidef → 0 ≤ (A*H).trace.re) : H.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro x
  let A := vecMulVec x (star x)
  have ha : A.PosSemidef := posSemidef_vecMulVec_self_star _
  have hp : (0:ℂ) ≤ ((A*H).trace.re:ℂ) := by exact_mod_cast ht A ha
  rw [product_trace ha.isHermitian hh,trace_mul_comm] at hp
  unfold A at hp
  rwa [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hp

end Bell.Gauge
