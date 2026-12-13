import Pencils.NonSOSModel

/-! A Toeplitz test depends only on the polynomial on the torus.
Its pairing with any Gram representation is nonnegative. -/
noncomputable section
namespace Pencils.NonSOS
open Matrix Exposure
open scoped ComplexOrder ComplexConjugate MatrixOrder

variable {J : Type} [Fintype J] {H X : Matrix J J ℂ}

theorem real_trace (hh : H.IsHermitian) (hx : X.IsHermitian) :
    (pairing H X : ℂ) = (H * X).trace := by
  change (((H * X).trace.re : ℝ) : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    hh.eq,hx.eq,Matrix.trace_mul_comm]

theorem positive_pairing [DecidableEq J] (hh : H.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ pairing H X := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.nonneg
  rw [hB,Matrix.star_eq_conjTranspose]
  exact pairing_nonneg B hx

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {f : (ι → ℂ) → ℝ}
  {T W V : Matrix (Grid m) (Grid m) ℂ}

theorem trace_congr (ht : MatrixToeplitz m T) (hw : W.IsHermitian) (hv : V.IsHermitian)
    (he : PhaseGram m f W) (hg : PhaseGram m f V) :
    (W * T).trace = (V * T).trace := by
  have hspan := Cayley.toeplitz_span ht
  clear ht
  induction hspan using Submodule.span_induction with
  | mem X h =>
    obtain ⟨ζ,rfl⟩ := h
    have hp : (Cayley.phase m ζ).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star (evalPhase m ζ.val)).isHermitian
    rw [← real_trace hw hp,← real_trace hv hp]
    exact congrArg Complex.ofReal ((he ζ.val ζ.property).symm.trans (hg ζ.val ζ.property))
  | zero => rw [Matrix.mul_zero,Matrix.mul_zero]
  | add X Y _ _ ih ik =>
    rw [Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,ih,ik]
  | smul c X _ ih =>
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,ih]

theorem obstruction (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hw : W.IsHermitian) (he : PhaseGram m f W) (hn : pairing W T < 0) :
    ¬ BoxGram m f ∧ ¬ BoxSOS m f := by
  have h : ¬ BoxGram m f := by
    rintro ⟨V,hv,hg⟩
    rw [pairing_apply,trace_congr ht hw hv.isHermitian he hg] at hn
    exact (not_lt.mpr (positive_pairing hv hp)) hn
  exact ⟨h,mt gram_iff_sos.mpr h⟩

end Pencils.NonSOS
