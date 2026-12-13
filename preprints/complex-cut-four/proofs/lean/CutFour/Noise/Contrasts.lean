import CutFour.Noise.Geometry
import CutFour.Noise.Minors

/-!
# Shifted principal minors and the contrast Gram matrix

Combine the six edge lengths with the four choices of deleted label.
The sign of the oriented volume disappears on squaring.
-/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutNoise

private theorem all_edges {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : C.IsHermitian)
    (h01 : 1 - ‖C 0 1‖ ^ 2 = 2/3) (h02 : 1 - ‖C 0 2‖ ^ 2 = 2/3)
    (h03 : 1 - ‖C 0 3‖ ^ 2 = 2/3) (h12 : 1 - ‖C 1 2‖ ^ 2 = 2/3)
    (h13 : 1 - ‖C 1 3‖ ^ 2 = 2/3) (h23 : 1 - ‖C 2 3‖ ^ 2 = 2/3) :
    ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3 := by
  have hs (i j) : ‖C j i‖ = ‖C i j‖ := by
    have h : conj (C i j) = C j i := hC.apply j i
    rw [← h, Complex.norm_conj]
  intro i j hij
  suffices 1 - ‖C i j‖ ^ 2 = 2/3 by linarith only [this]
  fin_cases i <;> fin_cases j <;>
    simp [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, h01, h02, h03, h12, h13, h23]
      at hij ⊢

/-- Bloch and contrast reduction for every rank-at-most-two four-label
correlation matrix, including the collinear and zero-volume cases. -/
theorem contrasts {C : Matrix (Fin 4) (Fin 4) ℂ}
    (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2) :
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosSemidef ∧ G.trace ≤ 1 ∧
      (CutPauli.o C) ^ 2 = 16 * G.det ∧
      minor (shift C) 0 = (lam - 1) * (n G - 2 * G 0 1 - 2 * G 0 2 - 2 * G 1 2) ∧
      minor (shift C) 1 = (lam - 1) * (n G + 2 * G 0 1 + 2 * G 0 2 - 2 * G 1 2) ∧
      minor (shift C) 2 = (lam - 1) * (n G + 2 * G 0 1 - 2 * G 0 2 + 2 * G 1 2) ∧
      minor (shift C) 3 = (lam - 1) * (n G - 2 * G 0 1 + 2 * G 0 2 + 2 * G 1 2) ∧
      (G = (1/3 : ℝ) • 1 → ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) := by
  obtain ⟨p, hu, he, hv⟩ := bloch_realization hp hd hr
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := contrast_edges he
  refine ⟨contrastGram p, contrast_pos p, contrast_trace p hu, contrast_det hv,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [minor_shift hp hd hr]
    change (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖C 1 2‖ ^ 2) +
      (1 - ‖C 1 3‖ ^ 2) + (1 - ‖C 2 3‖ ^ 2)) = _
    rw [h12, h13, h23]
    simp only [n, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · rw [minor_shift hp hd hr]
    change (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖C 0 2‖ ^ 2) +
      (1 - ‖C 0 3‖ ^ 2) + (1 - ‖C 2 3‖ ^ 2)) = _
    rw [h02, h03, h23]
    simp only [n, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · rw [minor_shift hp hd hr]
    change (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖C 0 1‖ ^ 2) +
      (1 - ‖C 0 3‖ ^ 2) + (1 - ‖C 1 3‖ ^ 2)) = _
    rw [h01, h03, h13]
    simp only [n, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · rw [minor_shift hp hd hr]
    change (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖C 0 1‖ ^ 2) +
      (1 - ‖C 0 2‖ ^ 2) + (1 - ‖C 1 2‖ ^ 2)) = _
    rw [h01, h02, h12]
    simp only [n, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · intro hG
    apply all_edges hp.1
    all_goals
      simp only [h01, h02, h03, h12, h13, h23, hG]
      simp +decide [Matrix.smul_apply]
      norm_num

end CutNoise
