import CutFour.Sic.Boundary

/-! # Saturation of the four triangle products at the tetrahedral endpoint -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic.Tangent

/-- At the noisy tetrahedral endpoint the common signed imaginary part of
the four triangle products has absolute value one eighth. -/
structure Origin (A : Four) (g : ℝ) : Prop where
  off : ∀ i j, i ≠ j → Complex.normSq (A i j) = 1/4
  minors : ∀ i, CutNoise.minor A i = 1/4
  orient : CutPauli.o A = 4 * g
  sq : g ^ 2 = 1/64
  abc : cyc A 0 1 2 = ↑g * I
  bcd : cyc A 1 2 3 = ↑(-g) * I
  acd : cyc A 0 2 3 = ↑g * I
  abd : cyc A 0 1 3 = ↑(-g) * I

private theorem saturation (a b c d : ℂ) (g : ℝ)
    (ha : Complex.normSq a = 1/64) (hb : Complex.normSq b = 1/64)
    (hc : Complex.normSq c = 1/64) (hd : Complex.normSq d = 1/64)
    (hs : a.im - b.im + c.im - d.im = 4 * g) (hg : g ^ 2 = 1/64) :
    a = ↑g * I ∧ b = ↑(-g) * I ∧ c = ↑g * I ∧ d = ↑(-g) * I := by
  have hsum : Complex.normSq (a - ↑g * I) + Complex.normSq (b - ↑(-g) * I) +
      Complex.normSq (c - ↑g * I) + Complex.normSq (d - ↑(-g) * I) = 0 := by
    simp [Complex.normSq_apply] at ha hb hc hd ⊢
    linarith only [ha, hb, hc, hd, hg, congrArg (fun r => r * g) hs]
  have h1 := Complex.normSq_nonneg (a - ↑g * I)
  have h2 := Complex.normSq_nonneg (b - ↑(-g) * I)
  have h3 := Complex.normSq_nonneg (c - ↑g * I)
  have h4 := Complex.normSq_nonneg (d - ↑(-g) * I)
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    linarith only [hsum, h1, h2, h3, h4]

theorem endpoint {C Y : Four}
    (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian) :
    ∃ g : ℝ, Origin (path C Y 0) g := by
  let A := path C Y 0
  have sq : (Real.sqrt 3 / 2) ^ 2 = 3/4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hoff (i j) (h : i ≠ j) : Complex.normSq (A i j) = 1/4 := by
    dsimp only [A]
    rw [path_off h]
    rw [Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero, map_mul,
      Complex.normSq_ofReal, ← pow_two, sq, Complex.normSq_eq_norm_sq, he i j h]
    norm_num
  have hc (i j k : Fin 4) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i) :
      Complex.normSq (cyc A i j k) = 1/64 := by
    rw [cyc, map_mul, map_mul, hoff _ _ h1, hoff _ _ h2, hoff _ _ h3]
    norm_num
  obtain ⟨hm, ho⟩ := tetrahedral_line hp hd hr he (Real.sqrt 3 / 2)
  have h6 : (Real.sqrt 3 / 2) ^ 6 = (3/4 : ℝ) ^ 3 := by
    rw [← sq, ← pow_mul]
  have hmin (i) : CutNoise.minor A i = 1/4 := by
    dsimp only [A]
    rw [path_zero, hm, sq]
    norm_num
  let g := CutPauli.o A / 4
  have hg : g ^ 2 = 1/64 := by
    dsimp only [g, A]
    rw [div_pow, path_zero, ho, h6]
    norm_num
  have hor : CutPauli.o A = 4 * g := by unfold g; ring
  have hA : A.IsHermitian := path_herm hp.1 hy 0
  obtain ⟨h1, h2, h3, h4⟩ := saturation _ _ _ _ g
    (hc 0 1 2 (by decide) (by decide) (by decide))
    (hc 1 2 3 (by decide) (by decide) (by decide))
    (hc 0 2 3 (by decide) (by decide) (by decide))
    (hc 0 1 3 (by decide) (by decide) (by decide))
    ((orientation hA).symm.trans hor) hg
  exact ⟨g, hoff, hmin, hor, hg, h1, h2, h3, h4⟩

end CutSic.Tangent
