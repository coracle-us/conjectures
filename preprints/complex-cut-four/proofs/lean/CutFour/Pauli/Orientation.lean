import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The alternating imaginary triple product

The determinant of the three differences of the four Bloch vectors is
exactly four times the signed Gram-coordinate orientation. No positivity,
constant diagonal or normalization is required for this identity.
-/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutPauli

/-- Oriented imaginary triple product, using label 3 as reference. -/
def o (G : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  (G 0 1 * G 1 2 * G 2 0 - G 3 1 * G 1 2 * G 2 3 -
    G 0 3 * G 3 2 * G 2 0 - G 0 1 * G 1 3 * G 3 0).im

/-- The three Pauli expectations for a two-coordinate complex column. -/
def bloch (u v : ℂ) : Fin 3 → ℝ :=
  ![2 * (conj u * v).re, 2 * (conj u * v).im, Complex.normSq u - Complex.normSq v]

theorem bloch_zero (u v : ℂ) : bloch u v 0 = 2 * (conj u * v).re := rfl

theorem bloch_one (u v : ℂ) : bloch u v 1 = 2 * (conj u * v).im := rfl

theorem bloch_two (u v : ℂ) :
    bloch u v 2 = Complex.normSq u - Complex.normSq v := rfl

/-- Three row differences from the last of four points in real three-space. -/
def differences (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p i.castSucc j - p 3 j

private def triple (p q r : Fin 3 → ℝ) : ℝ :=
  p 0 * (q 1 * r 2 - q 2 * r 1) + p 1 * (q 2 * r 0 - q 0 * r 2) +
  p 2 * (q 0 * r 1 - q 1 * r 0)

private theorem det_differences (p : Fin 4 → Fin 3 → ℝ) :
    (differences p).det =
      triple (p 0) (p 1) (p 2) - triple (p 3) (p 1) (p 2) -
      triple (p 0) (p 3) (p 2) - triple (p 0) (p 1) (p 3) := by
  rw [Matrix.det_fin_three]
  simp only [differences, Matrix.of_apply, triple]
  ring!

set_option maxHeartbeats 1500000 in
private theorem triple_bloch (u v w x y z : ℂ) :
    triple (bloch u v) (bloch w x) (bloch y z) =
      4 * ((conj u * w + conj v * x) * (conj w * y + conj x * z) *
        (conj y * u + conj z * v)).im := by
  simp only [triple, bloch_zero, bloch_one, bloch_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant identity has the sign convention of the ordered labels
0, 1, 2 and reference label 3. -/
theorem det_bloch {G : Matrix (Fin 4) (Fin 4) ℂ} {u v : Fin 4 → ℂ}
    (hg : ∀ i j, G i j = conj (u i) * u j + conj (v i) * v j) :
    (differences (fun i => bloch (u i) (v i))).det = 4 * o G := by
  rw [det_differences]
  simp only [triple_bloch, o, hg, Complex.sub_im, mul_sub]

/-- Every zero of the orientation gives an affine plane through all four
Bloch vectors, even if they are collinear or coincident. -/
theorem normal_of_zero {G : Matrix (Fin 4) (Fin 4) ℂ} {u v : Fin 4 → ℂ}
    (hg : ∀ i j, G i j = conj (u i) * u j + conj (v i) * v j) (ho : o G = 0) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧
      ∀ i, bloch (u i) (v i) ⬝ᵥ n = bloch (u 3) (v 3) ⬝ᵥ n := by
  let p := fun i => bloch (u i) (v i)
  have hd : (differences p).det = 0 := by rw [det_bloch hg, ho, mul_zero]
  obtain ⟨n, hn, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hh (i : Fin 3) : p i.castSucc ⬝ᵥ n = p 3 ⬝ᵥ n := by
    have h := congrFun hz i
    change (∑ j, (p i.castSucc j - p 3 j) * n j) = 0 at h
    simpa only [dotProduct, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using h
  refine ⟨n, hn, ?_⟩
  intro i
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · rfl

end CutPauli
