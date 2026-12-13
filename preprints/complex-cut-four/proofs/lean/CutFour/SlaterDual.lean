import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Extend

/-! # The real dual of the positive semidefinite cone on Hermitian matrices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutSlater

open scoped Matrix ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem complex_trace_representation (F : Matrix ι ι ℂ →ₗ[ℂ] ℂ) :
    ∃ T : Matrix ι ι ℂ, ∀ X, F X = (T * X).trace := by
  let T : Matrix ι ι ℂ := Matrix.of fun i j ↦ F (Matrix.single j i 1)
  refine ⟨T, ?_⟩
  intro X
  rw [Matrix.trace_mul_comm, Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_single_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change F (Matrix.single i j (X i j)) = (X i j) • F (Matrix.single i j 1)
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem hermitian_trace {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (T : Matrix ι ι ℂ) :
    (((selfAdjointPart ℝ T : Matrix ι ι ℂ) * X).trace).re = (T * X).trace.re := by
  have h : (Tᴴ * X).trace = star (T * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
  rw [selfAdjointPart_apply_coe, Matrix.star_eq_conjTranspose, Matrix.smul_mul,
    add_mul, Matrix.trace_smul, Matrix.trace_add, h, Complex.smul_re, Complex.add_re,
    Complex.star_def, Complex.conj_re, smul_add, invOf_two_smul_add_invOf_two_smul]

/-- A real-linear functional nonnegative on the complex PSD cone agrees on every
Hermitian input with trace against a PSD matrix. -/
theorem positive_dual (g : Matrix ι ι ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ g X) :
    ∃ Z : Matrix ι ι ℂ, Z.PosSemidef ∧
      ∀ X : Matrix ι ι ℂ, X.IsHermitian → g X = (Z * X).trace.re := by
  let F : Matrix ι ι ℂ →ₗ[ℂ] ℂ := Module.Dual.extendRCLike g
  obtain ⟨T, hT⟩ := complex_trace_representation F
  let Z : Matrix ι ι ℂ := selfAdjointPart ℝ T
  have hZ : Z.IsHermitian := (selfAdjointPart ℝ T).property
  have hr (X : Matrix ι ι ℂ) (hX : X.IsHermitian) : g X = (Z * X).trace.re := by
    rw [show (Z * X).trace.re = _ from hermitian_trace hX T, ← hT]
    exact (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) g X).symm
  refine ⟨Z, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hZ ?_, hr⟩
  intro x
  have hp := Matrix.posSemidef_vecMulVec_self_star x
  have hx := hg _ hp
  rw [hr _ hp.isHermitian, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hx
  exact Complex.nonneg_iff.mpr ⟨hx, (hZ.im_star_dotProduct_mulVec_self x).symm⟩

end CutSlater
