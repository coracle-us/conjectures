import CutFour.Sic.Gauge

/-! # Recovering the signs from three principal minors and one mixed minor -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

variable {B : Matrix (Fin 4) (Fin 4) ℂ}

theorem last_row (hB : B.IsHermitian) (hc : ∀ i, i ≠ 3 → B i 3 = ↑rad)
    (i : Fin 4) (hi : i ≠ 3) : B 3 i = ↑rad := by
  have h : conj (B i 3) = B 3 i := hB.apply 3 i
  rw [← h, hc i hi, Complex.conj_ofReal]

private theorem imaginary (hB : B.IsHermitian) (hd : ∀ i, B i i = 1) (hr : B.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖B i j‖ ^ 2 = 1/3) (hc : ∀ i, i ≠ 3 → B i 3 = ↑rad)
    (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) :
    B i j = ↑(B i j).im * I ∧ (B i j).im ^ 2 = rad ^ 2 := by
  have hz := subdet_zero hr ![i, j, 3] ![i, j, 3]
  rw [Matrix.det_fin_three] at hz
  change B i i * B j j * B 3 3 - B i i * B j 3 * B 3 j -
    B i j * B j i * B 3 3 + B i j * B j 3 * B 3 i +
    B i 3 * B j i * B 3 j - B i 3 * B j j * B 3 i = 0 at hz
  have hs : conj (B i j) = B j i := hB.apply j i
  rw [hd, hd, hd, hc i hi, hc j hj, last_row hB hc i hi, last_row hB hc j hj, ← hs] at hz
  have hm := he i j hij
  rw [Complex.sq_norm, Complex.normSq_apply] at hm
  have h := congrArg Complex.re hz
  simp [Complex.mul_re, Complex.mul_im] at h
  have h' : rad ^ 2 * (B i j).re = 1/3 * (B i j).re := by rw [rad_sq]
  have hzero : (B i j).re = 0 := by linarith only [h, h', hm, rad_sq]
  constructor
  · apply Complex.ext <;> simp [hzero]
  · rw [hzero] at hm
    linarith only [hm, rad_sq]

/-- In the gauge fixing the last column, the three top cyclic entries
are all equal and purely imaginary. -/
theorem cyclic_sign (hB : B.IsHermitian) (hd : ∀ i, B i i = 1) (hr : B.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖B i j‖ ^ 2 = 1/3) (hc : ∀ i, i ≠ 3 → B i 3 = ↑rad) :
    ∃ a : ℝ, a ^ 2 = rad ^ 2 ∧ B 0 1 = ↑a * I ∧ B 1 2 = ↑a * I ∧ B 0 2 = -(↑a * I) := by
  obtain ⟨ha, ha2⟩ := imaginary hB hd hr he hc 0 1 (by decide) (by decide) (by decide)
  obtain ⟨hb, hb2⟩ := imaginary hB hd hr he hc 1 2 (by decide) (by decide) (by decide)
  obtain ⟨hd', _⟩ := imaginary hB hd hr he hc 0 2 (by decide) (by decide) (by decide)
  have hz := subdet_zero hr ![0, 1, 3] ![1, 2, 3]
  rw [Matrix.det_fin_three] at hz
  change B 0 1 * B 1 2 * B 3 3 - B 0 1 * B 1 3 * B 3 2 -
    B 0 2 * B 1 1 * B 3 3 + B 0 2 * B 1 3 * B 3 1 +
    B 0 3 * B 1 1 * B 3 2 - B 0 3 * B 1 2 * B 3 1 = 0 at hz
  rw [hd 3, hd 1, hc 0 (by decide), hc 1 (by decide), last_row hB hc 1 (by decide),
    last_row hB hc 2 (by decide), ha, hb, hd'] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [Complex.mul_re, Complex.mul_im] at hre him
  have heq : (B 1 2).im = (B 0 1).im := by
    nlinarith only [hre, ha2, hb2]
  have hr' (x : ℝ) : rad ^ 2 * x = 1/3 * x := by rw [rad_sq]
  have hneg : (B 0 2).im = -(B 0 1).im := by
    linarith only [him, heq, hr' (B 0 1).im, hr' (B 1 2).im, hr' (B 0 2).im]
  refine ⟨(B 0 1).im, ha2, ha, ?_, ?_⟩
  · rw [hb, heq]
  · rw [hd', hneg, Complex.ofReal_neg, neg_mul]

end CutSic
