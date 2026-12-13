import CutFour.Noise.Bloch

/-! # Four unit vectors, their mean, and three orthogonal sign contrasts -/

noncomputable section
open scoped Matrix
open CutPauli
namespace CutNoise

private abbrev Points := Fin 4 → Fin 3 → ℝ
private abbrev Three := Matrix (Fin 3) (Fin 3) ℝ

private def rows (p : Points) : Three :=
  Matrix.of fun i j =>
    ![(p 0 j + p 1 j - p 2 j - p 3 j) / 4,
      (p 0 j - p 1 j + p 2 j - p 3 j) / 4,
      (p 0 j - p 1 j - p 2 j + p 3 j) / 4] i

private def mean (p : Points) (j : Fin 3) : ℝ :=
  (p 0 j + p 1 j + p 2 j + p 3 j) / 4

private theorem row0 (p : Points) (j) :
    rows p 0 j = (p 0 j + p 1 j - p 2 j - p 3 j) / 4 := rfl

private theorem row1 (p : Points) (j) :
    rows p 1 j = (p 0 j - p 1 j + p 2 j - p 3 j) / 4 := rfl

private theorem row2 (p : Points) (j) :
    rows p 2 j = (p 0 j - p 1 j - p 2 j + p 3 j) / 4 := rfl

/-- Gram matrix of the three equal-weight sign contrasts of four vectors. -/
def contrastGram (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rows p * (rows p)ᵀ

private theorem entry (p : Points) (i j) :
    contrastGram p i j = ∑ k, rows p i k * rows p j k := by
  simp only [contrastGram, Matrix.mul_apply, Matrix.transpose_apply]

theorem contrast_pos (p : Fin 4 → Fin 3 → ℝ) : (contrastGram p).PosSemidef := by
  rw [contrastGram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem mean_identity (p : Points) (k : Fin 3) :
    4 * (rows p 0 k * rows p 0 k + rows p 1 k * rows p 1 k +
      rows p 2 k * rows p 2 k + mean p k ^ 2) =
    p 0 k * p 0 k + p 1 k * p 1 k + p 2 k * p 2 k + p 3 k * p 3 k := by
  rw [row0, row1, row2, mean]
  ring

/-- The squared length of the mean is the exact trace deficit. -/
theorem contrast_trace (p : Fin 4 → Fin 3 → ℝ) (hu : ∀ i, p i ⬝ᵥ p i = 1) :
    (contrastGram p).trace ≤ 1 := by
  have h : (contrastGram p).trace + ∑ k, mean p k ^ 2 = 1 := by
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, entry]
    simp only [dotProduct, Fin.sum_univ_three] at hu
    linarith only [hu 0, hu 1, hu 2, hu 3, mean_identity p 0, mean_identity p 1,
      mean_identity p 2]
  have hm : 0 ≤ ∑ k, mean p k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, hm]

private theorem det_differences (p : Points) : (differences p).det = 16 * (rows p).det := by
  have h0 (j) : differences p 0 j = 2 * (rows p 0 j + rows p 1 j) := by
    change p 0 j - p 3 j = _
    rw [row0, row1]
    ring
  have h1 (j) : differences p 1 j = 2 * (rows p 0 j - rows p 2 j) := by
    change p 1 j - p 3 j = _
    rw [row0, row2]
    ring
  have h2 (j) : differences p 2 j = 2 * (rows p 1 j - rows p 2 j) := by
    change p 2 j - p 3 j = _
    rw [row1, row2]
    ring
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [h0, h1, h2]
  ring

/-- The squared orientation is sixteen times the contrast Gram determinant. -/
theorem contrast_det {p : Fin 4 → Fin 3 → ℝ} {s : ℝ} (h : (differences p).det = 4 * s) :
    s ^ 2 = 16 * (contrastGram p).det := by
  have hs : s = 4 * (rows p).det := by linarith only [h, det_differences p]
  rw [hs, contrastGram, Matrix.det_mul, Matrix.det_transpose]
  ring

private theorem gap_plus (p : Points) (i j : Fin 4) (a b : Fin 3) (q : ℝ)
    (hd : (p i - p j) ⬝ᵥ (p i - p j) = 4 * q)
    (h : ∀ k, p i k - p j k = 2 * (rows p a k + rows p b k)) :
    q = contrastGram p a a + contrastGram p b b + 2 * contrastGram p a b := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, h] at hd
  simp only [entry, Fin.sum_univ_three]
  linear_combination -hd / 4

private theorem gap_minus (p : Points) (i j : Fin 4) (a b : Fin 3) (q : ℝ)
    (hd : (p i - p j) ⬝ᵥ (p i - p j) = 4 * q)
    (h : ∀ k, p i k - p j k = 2 * (rows p a k - rows p b k)) :
    q = contrastGram p a a + contrastGram p b b - 2 * contrastGram p a b := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, h] at hd
  simp only [entry, Fin.sum_univ_three]
  linear_combination -hd / 4

/-- The six pair deficits, in lexicographic order on the original labels. -/
theorem contrast_edges {p : Fin 4 → Fin 3 → ℝ} {C : Matrix (Fin 4) (Fin 4) ℂ}
    (hd : ∀ i j, (p i - p j) ⬝ᵥ (p i - p j) = 4 * (1 - ‖C i j‖ ^ 2)) :
    let G := contrastGram p
    1 - ‖C 0 1‖ ^ 2 = G 1 1 + G 2 2 + 2 * G 1 2 ∧
    1 - ‖C 0 2‖ ^ 2 = G 0 0 + G 2 2 + 2 * G 0 2 ∧
    1 - ‖C 0 3‖ ^ 2 = G 0 0 + G 1 1 + 2 * G 0 1 ∧
    1 - ‖C 1 2‖ ^ 2 = G 0 0 + G 1 1 - 2 * G 0 1 ∧
    1 - ‖C 1 3‖ ^ 2 = G 0 0 + G 2 2 - 2 * G 0 2 ∧
    1 - ‖C 2 3‖ ^ 2 = G 1 1 + G 2 2 - 2 * G 1 2 := by
  refine ⟨gap_plus p 0 1 1 2 _ (hd 0 1) ?_, gap_plus p 0 2 0 2 _ (hd 0 2) ?_,
    gap_plus p 0 3 0 1 _ (hd 0 3) ?_, gap_minus p 1 2 0 1 _ (hd 1 2) ?_,
    gap_minus p 1 3 0 2 _ (hd 1 3) ?_, gap_minus p 2 3 1 2 _ (hd 2 3) ?_⟩
  all_goals intro k
  · rw [row1, row2]; ring
  · rw [row0, row2]; ring
  · rw [row0, row1]; ring
  · rw [row0, row1]; ring
  · rw [row0, row2]; ring
  · rw [row1, row2]; ring

end CutNoise
