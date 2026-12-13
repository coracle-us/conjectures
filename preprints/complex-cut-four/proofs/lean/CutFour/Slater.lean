import CutFour.SlaterExtension
import CutFour.SlaterDual

/-!
# A positive extension and complementary slackness for complex Hermitian matrices

These statements are dimension-independent and impose no rank assumptions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutSlater

open scoped Matrix ComplexOrder

/-- The restriction to a Hermitian subspace containing the identity of a
functional nonnegative on the subspace's PSD cone has a PSD trace representative. -/
theorem positive_extension {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) (oneS : (1 : Matrix ι ι ℂ) ∈ S)
    (hS : ∀ X ∈ S, Matrix.IsHermitian X) (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ)
    (hp : ∀ X ∈ S, Matrix.PosSemidef X → 0 ≤ f X) :
    ∃ Z : Matrix ι ι ℂ, Z.PosSemidef ∧ ∀ X ∈ S, f X = (Z * X).trace.re := by
  obtain ⟨g, he, hg⟩ := extend_functional S oneS hS f hp
  obtain ⟨Z, hZ, hr⟩ := positive_dual g hg
  exact ⟨Z, hZ, fun X hX ↦ (he X hX).symm.trans (hr X (hS X hX))⟩

open scoped MatrixOrder in
/-- Zero trace pairing of PSD matrices forces their product to vanish. -/
theorem zero_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Z : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hZ : Z.PosSemidef) (h : (Z * X).trace.re = 0) : X * Z = 0 := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hZ.nonneg
  have ht : ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace.re = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← mul_assoc, mul_assoc B, Matrix.trace_mul_cycle]
    exact h
  have hi := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (A * Bᴴ)).trace_nonneg
  have hz : A * Bᴴ = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext ht hi.2.symm)
  rw [Matrix.star_eq_conjTranspose B, mul_assoc, ← mul_assoc A Bᴴ, hz, Matrix.zero_mul, mul_zero]

end CutSlater
