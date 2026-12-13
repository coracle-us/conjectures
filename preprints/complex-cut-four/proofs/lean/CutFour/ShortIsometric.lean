import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
open scoped MatrixOrder ComplexConjugate InnerProductSpace
open Module (finrank)
namespace CutShort

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]

/-- Equal Gram arrays give the same norm for every linear combination. -/
theorem lc_norm (u v : J → H) (hg : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (a : J → ℂ) :
    ‖Fintype.linearCombination ℂ u a‖ = ‖Fintype.linearCombination ℂ v a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hg]

/-- A simultaneous shift on dependent columns extends to a unitary. -/
theorem extend_gram [FiniteDimensional ℂ H] (u v : J → H)
    (hg : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ j, U (u j) = v j := by
  classical
  let f := Fintype.linearCombination ℂ u
  let g := Fintype.linearCombination ℂ v
  have hn : ∀ a, ‖f a‖ = ‖g a‖ := lc_norm u v hg
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  have idr (x : LinearMap.range f) : f (r x) = (x : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hr x)
  let L : LinearMap.range f →ₗᵢ[ℂ] H :=
    { toLinearMap := g.comp r
      norm_map' := by
        intro x
        change ‖g (r x)‖ = _
        rw [← hn, idr]
        rfl }
  have sur : Function.Surjective L.extend :=
    LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L.extend sur, ?_⟩
  have acts (a : J → ℂ) : L.extend (f a) = g a := by
    rw [show f a = (f.rangeRestrict a : H) from rfl, L.extend_apply]
    change g (r (f.rangeRestrict a)) = g a
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, ← hn, map_sub, idr]
    simp
  intro j
  change L.extend (u j) = v j
  simpa [f, g, Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using
    acts (Pi.single j 1)

end CutShort

