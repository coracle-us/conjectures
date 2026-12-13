import CutFour.Sic.Combine
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The equality polynomial is strictly negative inside the segment near a tetrahedron

The second input need only be Hermitian with unit diagonal and the indicated
modulus bounds. In particular it need not have low rank.
-/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Filter
namespace CutSic

variable {C Y : Matrix (Fin 4) (Fin 4) ℂ}

/-- The derivative at a tetrahedral input in the original labels. -/
theorem path_hasDerivAt (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian)
    (hyd : ∀ i, Y i i = 1) :
    HasDerivAt (fun t => F (path C Y t)) (3 * Tangent.edgeSum (Tangent.ratio C Y)) 0 := by
  obtain ⟨_, h⟩ := Tangent.endpoint hp hd hr he hy
  exact Tangent.derivative hp.1 hd he hy hyd h

theorem F_at_zero (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian) :
    F (path C Y 0) = 0 := by
  obtain ⟨g, h⟩ := Tangent.endpoint hp hd hr he hy
  have hs : (CutPauli.o (path C Y 0)) ^ 2 = 1/4 := by
    rw [h.orient, mul_pow, h.sq]
    norm_num
  simp only [F, h.minors, hs]
  norm_num

/-- For all sufficiently small positive mixing parameters the equality
polynomial is strictly negative. -/
theorem negative_near_zero (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian)
    (hyd : ∀ i, Y i i = 1) (hye : ∀ i j, i ≠ j → ‖Y i j‖ ^ 2 ≤ 1/3) (hne : Y ≠ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F (path C Y t) < 0 := by
  have hder := path_hasDerivAt hp hd hr he hy hyd
  have hn : 3 * Tangent.edgeSum (Tangent.ratio C Y) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Tangent.edges_negative hp.1 hd he hy hyd hye hne)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (F (path C Y (0+t)) - F (path C Y 0)) < 0 :=
    hder.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
  filter_upwards [hs, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht hi
  rw [zero_add, F_at_zero hp hd hr he hy, sub_zero, smul_eq_mul] at ht
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hi.1.le) h)) ht

/-- A segment joining distinct inputs of the prescribed kind cannot lie
entirely on the equality hypersurface after the sharp noise scaling. -/
theorem nonzero_segment (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian)
    (hyd : ∀ i, Y i i = 1) (hye : ∀ i j, i ≠ j → ‖Y i j‖ ^ 2 ≤ 1/3) (hne : Y ≠ C) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      F (1 + (Real.sqrt 3 / 2) • (((1-t) • C + t • Y) - 1)) ≠ 0 := by
  have h := negative_near_zero hp hd hr he hy hyd hye hne
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hn⟩ := (hi.and h).exists
  exact ⟨t, ht, hn.ne⟩

end CutSic
