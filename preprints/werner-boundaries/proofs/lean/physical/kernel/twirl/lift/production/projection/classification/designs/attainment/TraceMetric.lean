import MinimumMass

/-! # Trace norm via the matrix absolute value -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

def magnitude (X : Operator ι β) : Operator ι β := CFC.abs X

def traceNorm (X : Operator ι β) : ℝ := (magnitude X).trace.re

omit [Nonempty β] in
theorem magnitude_positive (X : Operator ι β) : (magnitude X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)

omit [Nonempty β] in
theorem magnitude_square (X : Operator ι β) :
    (magnitude X)ᴴ * magnitude X = Xᴴ * X := by
  rw [(magnitude_positive X).isHermitian.eq]
  exact CFC.abs_mul_abs X

omit [Nonempty β] in
theorem continuous_traceNorm : Continuous (traceNorm (ι:=ι) (β:=β)) :=
  Complex.continuous_re.comp CFC.continuous_abs.matrix_trace

omit [Nonempty β] in
theorem traceNorm_zero : traceNorm (0 : Operator ι β) = 0 := by
  simp [traceNorm,magnitude,CFC.abs_zero]

end WBBoundary.Attainment
