import CutFour.Pauli.Orientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp

/-!
# Averaging the orientation of single-atom residuals

Along any phase projector direction the orientation is affine. In a cyclic
triple the second-order coefficient is a sum over its three directed edges.
In the alternating sum the remaining opposite edges have opposite imaginary
parts. This argument requires neither a positive matrix nor a rank hypothesis.
-/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutPauli

private abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

private def tri (G : Four) (i j k : Fin 4) : ℂ := G i j * G j k * G k i

private def first (G A : Four) (i j k : Fin 4) : ℂ :=
  A i j * G j k * G k i + G i j * A j k * G k i + G i j * G j k * A k i

private def edge (G A : Four) (i j : Fin 4) : ℝ := (G i j * A j i).im

private def alt (f : Fin 4 → Fin 4 → Fin 4 → ℂ) : ℝ :=
  (f 0 1 2 - f 3 1 2 - f 0 3 2 - f 0 1 3).im

/-- The real linear first variation of the orientation at G. -/
def variation (G : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] ℝ where
  toFun A := alt (first G A)
  map_add' A B := by
    simp only [alt, first, Matrix.add_apply, add_mul, mul_add, Complex.add_im, Complex.sub_im]
    ring
  map_smul' t A := by
    simp only [alt, first, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm,
      ← smul_add, ← smul_sub, Complex.smul_im, RingHom.id_apply]

/-- Homogeneity of degree three gives the factor three in the average. -/
theorem variation_self (G : Matrix (Fin 4) (Fin 4) ℂ) : variation G G = 3 * o G := by
  change alt (first G G) = 3 * o G
  simp only [o, alt, first, Complex.add_im, Complex.sub_im]
  ring

private theorem edge_reverse {G A : Four} (hG : G.IsHermitian) (hA : A.IsHermitian)
    (i j : Fin 4) : edge G A i j = -edge G A j i := by
  unfold edge
  rw [← hG.apply i j, ← hA.apply j i, Complex.star_def, ← map_mul, Complex.conj_im]

private theorem atom_rules (y : Fin 4 → ℂ) (hy : ∀ i, ‖y i‖ = 1) :
    let A := Matrix.vecMulVec y (star y)
    A.IsHermitian ∧ (∀ i j k, A i j * A j k = A i k) ∧ ∀ i, A i i = 1 := by
  have hd (i) : y i * conj (y i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy, one_pow, Complex.ofReal_one]
  refine ⟨?_, ?_, hd⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]
  · intro i j k
    change y i * conj (y j) * (y j * conj (y k)) = y i * conj (y k)
    calc
      _ = y i * conj (y k) * (y j * conj (y j)) := by ring
      _ = _ := by rw [hd, mul_one]

private theorem triangle_formula {G A : Four} (t : ℝ)
    (hm : ∀ i j k, A i j * A j k = A i k) (hd : ∀ i, A i i = 1) (i j k : Fin 4) :
    (tri (G - t • A) i j k).im =
      (tri G i j k).im - t * (first G A i j k).im +
      t ^ 2 * (edge G A i j + edge G A j k + edge G A k i) := by
  have expand :
      tri (G - t • A) i j k = tri G i j k - (t : ℂ) * first G A i j k +
        ↑(t ^ 2) * (G i j * A j i + G j k * A k j + G k i * A i k) - ↑(t ^ 3) := by
    calc
      _ = tri G i j k - (t : ℂ) * first G A i j k +
          ↑(t ^ 2) * (G i j * (A j k * A k i) + G j k * (A k i * A i j) +
            G k i * (A i j * A j k)) - ↑(t ^ 3) * (A i j * A j k * A k i) := by
        simp only [tri, first, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_pow]
        ring
      _ = _ := by simp only [hm, hd, mul_one]
  rw [expand]
  simp only [edge, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero]

/-- The signed imaginary triple product loses its quadratic and cubic terms
when the direction is a phase atom. -/
theorem orientation_sub_atom {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : G.IsHermitian)
    (y : Fin 4 → ℂ) (hy : ∀ i, ‖y i‖ = 1) (t : ℝ) :
    o (G - t • Matrix.vecMulVec y (star y)) =
      o G - t * variation G (Matrix.vecMulVec y (star y)) := by
  let A := Matrix.vecMulVec y (star y)
  obtain ⟨ha, hm, hd⟩ := atom_rules y hy
  change alt (tri (G - t • A)) = alt (tri G) - t * alt (first G A)
  simp only [A, alt, Complex.sub_im, triangle_formula t hm hd]
  rw [edge_reverse hG ha 3 0, edge_reverse hG ha 3 1, edge_reverse hG ha 3 2]
  ring

/-- The weighted orientation of the residuals vanishes at total leverage
three. The weights may be signed and the finite family may have repetitions. -/
theorem orientation_average {ι : Type*} [Fintype ι] {G : Matrix (Fin 4) (Fin 4) ℂ}
    (w t : ι → ℝ) (y : ι → Fin 4 → ℂ) (ht : ∀ i, t i ≠ 0)
    (hy : ∀ i j, ‖y i j‖ = 1) (hs : ∑ i, w i / t i = 3)
    (hg : G = ∑ i, w i • Matrix.vecMulVec (y i) (star (y i))) :
    ∑ i, (w i / t i) * o (G - t i • Matrix.vecMulVec (y i) (star (y i))) = 0 := by
  have hh : G.IsHermitian := by
    rw [hg, Matrix.IsHermitian]
    apply Matrix.ext
    intro i j
    simp [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Complex.real_smul, mul_comm]
  have he (i) :
      (w i / t i) * o (G - t i • Matrix.vecMulVec (y i) (star (y i))) =
      (w i / t i) * o G - variation G (w i • Matrix.vecMulVec (y i) (star (y i))) := by
    rw [orientation_sub_atom hh (y i) (hy i), mul_sub, ← mul_assoc, div_mul_cancel₀ _ (ht i),
      map_smul, smul_eq_mul]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, ← map_sum, ← hg, variation_self, sub_self]

end CutPauli
