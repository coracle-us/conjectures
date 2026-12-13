import CutFour.Sic.Line
import CutFour.Noise.Geometry
import Mathlib.Tactic.LinearCombination

/-!
# The sharpness formulas for every equiangular four-vector frame

These formulas use only the six distances and the rank bound. They are
independent of any choice of canonical phases or permutation.
-/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic

variable {C : Matrix (Fin 4) (Fin 4) ℂ}

/-- Every three-by-three submatrix vanishes in determinant, also for
different row and column selections. -/
theorem subdet_zero (hr : C.rank ≤ 2) (a b : Fin 3 → Fin 4) :
    (C.submatrix a b).det = 0 := by
  by_contra h
  have hle := (C.rank_submatrix_le a b).trans hr
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hle
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hle

private theorem three_line {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hd : ∀ i, B i i = 1)
    (he : ∀ i j, i ≠ j → ‖B i j‖ ^ 2 = 1/3) (hz : B.det = 0) (s : ℝ) :
    (1 + s • (B - 1)).det.re = 1 - s ^ 2 := by
  have hn (i j) (h : i ≠ j) : B i j * B j i = 1/3 := by
    have hs : conj (B i j) = B j i := hB.apply j i
    rw [← hs, Complex.mul_conj, Complex.normSq_eq_norm_sq, he i j h]
    norm_num
  have hdet : (1 + s • (B - 1)).det = Complex.ofReal (1 - s ^ 2) := by
    calc
      _ = Complex.ofReal (1 - s ^ 2) + (s : ℂ) ^ 3 * B.det +
          ((s : ℂ) ^ 3 - (s : ℂ) ^ 2) *
            (B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1 - 1) := by
        rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp +decide [Complex.real_smul, hd]
        ring
      _ = _ := by
        rw [hz, hn 0 1 (by decide), hn 0 2 (by decide), hn 1 2 (by decide)]
        ring
  rw [hdet, Complex.ofReal_re]

theorem scale_o (C : Matrix (Fin 4) (Fin 4) ℂ) (s : ℝ) :
    CutPauli.o (1 + s • (C - 1)) = s ^ 3 * CutPauli.o C := by
  simp +decide [CutPauli.o, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

theorem tetrahedral_o (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) :
    (CutPauli.o C) ^ 2 = 16/27 := by
  obtain ⟨p, _, hdist, hdet⟩ := CutNoise.bloch_realization hp hd hr
  obtain ⟨a, b, c, d, e, f⟩ := CutNoise.contrast_edges hdist
  rw [he 0 1 (by decide)] at a
  rw [he 0 2 (by decide)] at b
  rw [he 0 3 (by decide)] at c
  rw [he 1 2 (by decide)] at d
  rw [he 1 3 (by decide)] at e
  rw [he 2 3 (by decide)] at f
  let G := CutNoise.contrastGram p
  have x : G 0 1 = 0 := by linarith only [c, d]
  have y : G 0 2 = 0 := by linarith only [b, e]
  have z : G 1 2 = 0 := by linarith only [a, f]
  have l : G 0 0 = 1/3 := by linarith only [a, b, c, d, e, f]
  have m : G 1 1 = 1/3 := by linarith only [a, b, c, d, e, f]
  have n : G 2 2 = 1/3 := by linarith only [a, b, c, d, e, f]
  rw [CutNoise.contrast_det hdet]
  change 16 * G.det = _
  rw [Matrix.det_fin_three, x, y, z, l, m, n]
  ring

/-- The orientation and all four principal minors along any tetrahedral ray. -/
theorem tetrahedral_line (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (s : ℝ) :
    (∀ i : Fin 4, CutNoise.minor (1 + s • (C - 1)) i = 1 - s ^ 2) ∧
    (CutPauli.o (1 + s • (C - 1))) ^ 2 = 16/27 * s ^ 6 := by
  constructor
  · intro i
    simp only [CutNoise.minor, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.submatrix_one _ Fin.succAbove_right_injective]
    exact three_line (hp.submatrix i.succAbove).1 (fun j => hd (i.succAbove j))
      (fun _ _ h => he _ _ (Fin.succAbove_right_injective.ne h))
      (subdet_zero hr i.succAbove i.succAbove) s
  · rw [scale_o, mul_pow, tetrahedral_o hp hd hr he]
    ring

end CutSic
