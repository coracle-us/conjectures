import CutFour.Sic.Boundary

/-! # Edgewise logarithmic derivatives at a tetrahedron -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic.Tangent

/-- The relative derivative of each off-diagonal entry. The diagonal
values are immaterial. No nonzero-denominator convention is required. -/
def ratio (C Y : Four) : Four :=
  Matrix.of fun i j => 3 * conj (C i j) * Y i j - 1

def edgeSum (R : Four) : ℝ :=
  (R 0 1).re + (R 0 2).re + (R 0 3).re + (R 1 2).re + (R 1 3).re + (R 2 3).re

def loopSum (R : Four) (i j k : Fin 4) : ℂ := R i j + R j k + R k i

theorem ratio_herm {C Y : Four} (hC : C.IsHermitian) (hY : Y.IsHermitian) :
    (ratio C Y).IsHermitian := by
  apply Matrix.ext
  intro i j
  have hc : conj (C i j) = C j i := hC.apply j i
  have hy : conj (Y j i) = Y i j := hY.apply i j
  simp only [Matrix.conjTranspose_apply, ratio, Matrix.of_apply, Complex.star_def,
    map_sub, map_mul, map_one, map_ofNat, starRingEnd_self_apply, hc, hy]

/-- The four triangle sums count each real edge twice. The signed
circulation of their imaginary parts vanishes. -/
theorem loop_identities {R : Four} (hR : R.IsHermitian) :
    (loopSum R 0 1 2).re + (loopSum R 1 2 3).re +
      (loopSum R 0 2 3).re + (loopSum R 0 1 3).re = 2 * edgeSum R ∧
    (loopSum R 0 1 2).im - (loopSum R 1 2 3).im +
      (loopSum R 0 2 3).im - (loopSum R 0 1 3).im = 0 := by
  have hs (i j) : R j i = conj (R i j) := (hR.apply j i).symm
  simp only [loopSum, edgeSum, hs 0 2, hs 0 3, hs 1 3, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  constructor <;> ring

private theorem deviation (x y : ℂ) (hx : ‖x‖ ^ 2 = 1/3) (hy : ‖y‖ ^ 2 ≤ 1/3) :
    (3 * conj x * y - 1).re ≤ 0 ∧ ((3 * conj x * y - 1).re = 0 → y = x) := by
  rw [Complex.sq_norm] at hx hy
  have he : (3 * conj x * y - 1).re =
      3/2 * (Complex.normSq y - 1/3 - Complex.normSq (y - x)) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hx ⊢
    linarith only [hx]
  rw [he]
  have hn := Complex.normSq_nonneg (y - x)
  constructor
  · linarith only [hy, hn]
  · intro h
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    linarith only [hy, hn, h]

/-- The edge sum is strictly negative as soon as the inputs are distinct.
Only the second input's Hermitian symmetry, diagonal and six modulus bounds
are used. -/
theorem edges_negative {C Y : Four} (hc : C.IsHermitian)
    (hd : ∀ i, C i i = 1) (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3)
    (hy : Y.IsHermitian) (hyd : ∀ i, Y i i = 1)
    (hye : ∀ i j, i ≠ j → ‖Y i j‖ ^ 2 ≤ 1/3) (hne : Y ≠ C) :
    edgeSum (ratio C Y) < 0 := by
  have h (i j : Fin 4) (hij : i ≠ j) :
      (ratio C Y i j).re ≤ 0 ∧ ((ratio C Y i j).re = 0 → Y i j = C i j) :=
    deviation _ _ (he i j hij) (hye i j hij)
  have a := h 0 1 (by decide)
  have b := h 0 2 (by decide)
  have c := h 0 3 (by decide)
  have d := h 1 2 (by decide)
  have e := h 1 3 (by decide)
  have f := h 2 3 (by decide)
  by_contra! hn
  unfold edgeSum at hn
  have hupper : Y 0 1 = C 0 1 ∧ Y 0 2 = C 0 2 ∧ Y 0 3 = C 0 3 ∧
      Y 1 2 = C 1 2 ∧ Y 1 3 = C 1 3 ∧ Y 2 3 = C 2 3 := by
    refine ⟨a.2 ?_, b.2 ?_, c.2 ?_, d.2 ?_, e.2 ?_, f.2 ?_⟩ <;>
      linarith only [hn, a.1, b.1, c.1, d.1, e.1, f.1]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hupper
  have hij (i j : Fin 4) (hlt : i < j) : Y i j = C i j := by
    fin_cases i <;> fin_cases j <;>
      simp +decide [h01, h02, h03, h12, h13, h23] at hlt ⊢
  apply hne
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hl | heq | hg
  · exact hij i j hl
  · rw [heq, hd, hyd]
  · rw [← hy.apply i j, ← hc.apply i j, hij j i hg]

end CutSic.Tangent
