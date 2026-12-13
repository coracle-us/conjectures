import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Two-coordinate Gram realization

Factor through the span of the columns of a square root, so the resulting
coordinates are indexed by the actual rank. This proof only uses Mathlib.
-/

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate InnerProductSpace
open Module (finrank)
namespace CutPauli

/-- A rank-two PSD matrix on four labels is the Gram matrix of four columns
of two complex coordinates. -/
theorem two_coordinates {G : Matrix (Fin 4) (Fin 4) ℂ}
    (hp : G.PosSemidef) (hr : G.rank = 2) :
    ∃ u v : Fin 4 → ℂ, ∀ i j, G i j = conj (u i) * u j + conj (v i) * v j := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  let e := (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm
  let S := Submodule.span ℂ (Set.range (e ∘ C.col))
  have hS : finrank ℂ S = 2 := by
    have h := e.finrank_map_eq (Submodule.span ℂ (Set.range C.col))
    rw [Submodule.map_span, ← Set.range_comp] at h
    rw [hC, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols] at hr
    exact h.trans hr
  let g : Fin 4 → S := fun i =>
    ⟨e (C.col i), Submodule.subset_span (Set.mem_range_self i)⟩
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hS)
  have hg : Matrix.gram ℂ g = G := by
    apply Matrix.ext
    intro i j
    rw [Matrix.gram_apply, Submodule.coe_inner, hC, Matrix.mul_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [RCLike.inner_apply', Matrix.conjTranspose_apply]
    rfl
  refine ⟨fun i => b.repr (g i) 0, fun i => b.repr (g i) 1, ?_⟩
  intro i j
  rw [← hg, Matrix.gram_eq_conjTranspose_mul b g, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

end CutPauli
