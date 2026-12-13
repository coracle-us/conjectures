import CutFour.Pauli.Rotation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! # From constant moduli to phase projectors -/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutPauli

/-- A constant-modulus column gives a scaled phase projector. A zero column
is allowed and then its phase choice is immaterial. -/
private theorem column_phase (f : Fin 4 → ℂ)
    (hf : ∀ i, Complex.normSq (f i) = Complex.normSq (f 3)) :
    ∃ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) ∧
      ∀ i j, conj (f i) * f j = (Complex.normSq (f 3) : ℂ) * (x i * conj (x j)) := by
  by_cases h : f 3 = 0
  · have hz (i) : f i = 0 :=
      Complex.normSq_eq_zero.mp ((hf i).trans (Complex.normSq_eq_zero.mpr h))
    refine ⟨fun _ => 1, fun _ => norm_one, ?_⟩
    intro i j
    simp [hz]
  have hr : ‖f 3‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hc : (↑‖f 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hnorm (i) : ‖f i‖ = ‖f 3‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, hf]
  refine ⟨fun i => conj (f i) / ↑‖f 3‖, ?_, ?_⟩
  · intro i
    rw [norm_div, Complex.norm_conj, hnorm, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _), div_self hr]
  · intro i j
    rw [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp

/-- The two-phase decomposition for any given two-coordinate Gram realization,
including dependent columns. -/
theorem two_phase_of_coordinates {G : Matrix (Fin 4) (Fin 4) ℂ} {d : ℝ} {u v : Fin 4 → ℂ}
    (hg : ∀ i j, G i j = conj (u i) * u j + conj (v i) * v j)
    (hdiag : ∀ i, G i i = (d : ℂ)) (ho : o G = 0) :
    ∃ (a b : ℝ) (x y : Fin 4 → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = d ∧
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖y i‖ = 1) ∧
      G = a • Matrix.vecMulVec x (star x) + b • Matrix.vecMulVec y (star y) := by
  obtain ⟨s, f, g, hs, hsG, hf, hg', hsum⟩ := constant_columns hg hdiag ho
  obtain ⟨x, hx, hfx⟩ := column_phase f hf
  obtain ⟨y, hy, hgy⟩ := column_phase g hg'
  refine ⟨Complex.normSq (f 3) / s, Complex.normSq (g 3) / s, x, y,
    div_nonneg (Complex.normSq_nonneg _) hs.le, div_nonneg (Complex.normSq_nonneg _) hs.le,
    ?_, hx, hy, ?_⟩
  · rw [← add_div, hsum, mul_div_cancel_left₀ d hs.ne']
  · apply Matrix.ext
    intro i j
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    apply mul_left_cancel₀ hs'
    rw [← hsG i j, hfx i j, hgy i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.real_smul, Complex.ofReal_div]
    field_simp

end CutPauli
