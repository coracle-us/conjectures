import Pencils.RealNonSOSModel

/-! Equality on valid binary inputs forces equality on all multihankel
tests. A negative pairing therefore obstructs all supported square sums. -/
noncomputable section
namespace Pencils.RealNonSOS
open Matrix Exposure Cayley
open scoped ComplexOrder MatrixOrder

variable {J : Type} [Fintype J]

theorem cast_pairing (H R : Matrix J J ℝ) :
    (pairing H R : ℂ) = (extend H * extend R).trace := by
  change ((H * R).trace : ℂ) = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,extend_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {R H G : Matrix (Grid m) (Grid m) ℝ}

omit [DecidableEq ι] in
theorem extended_outer (m : ι → ℕ) (u v : ι → ℝ) :
    extend (vecMulVec (evalReal m u v) (evalReal m u v)) = outer (vector m u v) := by
  ext x y
  simp only [extend_apply,Matrix.vecMulVec_apply,outer_apply,vector,Complex.conj_ofReal,
    Complex.ofReal_mul]

theorem trace_congr (hh : MatrixHankel m R)
    (he : ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → binaryValue m H u v = binaryValue m G u v) :
    pairing H R = pairing G R := by
  have hspan := hankel_span (M := extend R) (fun x y z w h ↦ congrArg Complex.ofReal (hh x y z w h))
  apply Complex.ofReal_injective
  rw [cast_pairing,cast_pairing]
  suffices h : ∀ Y ∈ Submodule.span ℂ (Set.range (affine m)),
      (extend H * Y).trace = (extend G * Y).trace from h _ hspan
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨v,rfl⟩ := h
    rw [affine,← extended_outer,← cast_pairing,← cast_pairing]
    exact congrArg Complex.ofReal (he 1 v (fun _ ↦ Or.inl one_ne_zero))
  | zero => rw [Matrix.mul_zero,Matrix.mul_zero]
  | add X Y _ _ ih ik =>
    rw [Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,ih,ik]
  | smul c X _ ih =>
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,ih]

theorem obstruction (hp : R.PosSemidef) (hh : MatrixHankel m R) (hn : pairing H R < 0) :
    ¬ BinaryGram m (binaryValue m H) ∧ ¬ BinarySOS m (binaryValue m H) := by
  have hg : ¬ BinaryGram m (binaryValue m H) := by
    rintro ⟨G,hG,he⟩
    rw [trace_congr hh he] at hn
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
    rw [hB,Matrix.star_eq_conjTranspose] at hn
    exact (not_lt.mpr (pairing_nonneg B hp)) hn
  exact ⟨hg,mt gram_iff_sos.mpr hg⟩

end Pencils.RealNonSOS
