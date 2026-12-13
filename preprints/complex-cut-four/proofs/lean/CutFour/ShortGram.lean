import CutFour.ShortIsometric

noncomputable section
open scoped MatrixOrder ComplexConjugate InnerProductSpace
open Module (finrank)
namespace CutShort

open scoped ComplexOrder

variable {J : Type} [Fintype J]

/-- Every finite complex PSD matrix has spanning Gram vectors. -/
theorem gram_space [DecidableEq J] (M : Matrix J J ℂ) (hp : M.PosSemidef) :
    ∃ (S : Submodule ℂ (EuclideanSpace ℂ J)) (g : J → S),
      Submodule.span ℂ (Set.range g) = ⊤ ∧ ∀ x y, ⟪g x, g y⟫_ℂ = M x y := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let e := (WithLp.linearEquiv 2 ℂ (J → ℂ)).symm
  let f := e ∘ C.col
  let S := Submodule.span ℂ (Set.range f)
  let g : J → S := fun x => ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
  refine ⟨S, g, ?_, ?_⟩
  · apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  · intro x y
    rw [Submodule.coe_inner, hC, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply', Matrix.conjTranspose_apply]
    rfl

/-- Works also for a subfamily, such as the block based at zero. -/
theorem gram_rank {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (g : J → H) (M : Matrix J J ℂ)
    (hg : ∀ x y, ⟪g x, g y⟫_ℂ = M x y) :
    finrank ℂ (Submodule.span ℂ (Set.range g)) = M.rank := by
  let b := stdOrthonormalBasis ℂ H
  let e := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ H) → ℂ))
  let C : Matrix (Fin (finrank ℂ H)) J ℂ := Matrix.of (fun i x => e (g x) i)
  have hM : M = C.conjTranspose * C := by
    ext x y
    rw [← hg, ← b.repr.inner_map_map, Matrix.mul_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply', Matrix.conjTranspose_apply]
    rfl
  rw [hM, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols]
  have h := e.finrank_map_eq (Submodule.span ℂ (Set.range g))
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h.symm

end CutShort

