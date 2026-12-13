import Pencils.Model

/-!
A symmetric linear relation admits a regular shear. Distinct bad parameters
give orthogonal nonzero vectors. After choosing a regular parameter, a
projection and an adjoint provide a symmetric completion.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Pencils.Chart

variable {D H : Type} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- If all shears failed, the second components of vertical vectors would give
an infinite orthogonal family. -/
private theorem regular_slope (M N : D →ₗ[ℝ] H)
    (h : ∀ u v, ⟪M u, N v⟫ = ⟪N u, M v⟫) :
    ∃ t : ℝ, ∀ u, M u + t • N u = 0 → N u = 0 := by
  by_contra! hbad
  choose u hu hn using hbad
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (fun t => N (u t))
  apply linearIndependent_of_ne_zero_of_inner_eq_zero hn
  intro t s hts
  have he := h (u t) (u s)
  rw [eq_neg_of_add_eq_zero_left (hu t), eq_neg_of_add_eq_zero_left (hu s),
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    neg_inj] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hts

/-- Complete the operator `M u ↦ N u`. With a lift R of projection onto the
range of M, put P = MR and B = NR. The completion is B + B* (1 - P). -/
private theorem completion (M N : D →ₗ[ℝ] H)
    (h : ∀ u v, ⟪M u, N v⟫ = ⟪N u, M v⟫)
    (hk : ∀ u, M u = 0 → N u = 0) :
    ∃ A : Module.End ℝ H, A.IsSymmetric ∧ ∀ u, A (M u) = N u := by
  obtain ⟨L, hL⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  let R : H →ₗ[ℝ] D := L.comp M.range.orthogonalProjectionOnto.toLinearMap
  have hr (u : D) : M (R (M u)) = M u := by
    change M (L (M.range.orthogonalProjectionOnto (M.rangeRestrict u).val)) = M u
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact congrArg Subtype.val (DFunLike.congr_fun hL (M.rangeRestrict u))
  let B := N.comp R
  let P := M.comp R
  refine ⟨B + B.adjoint.comp (LinearMap.id - P), ?_, ?_⟩
  · intro x y
    change ⟪B x + B.adjoint (x - P x), y⟫ = ⟪x, B y + B.adjoint (y - P y)⟫
    rw [inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right, inner_sub_left, inner_sub_right]
    have hp : ⟪P x, B y⟫ = ⟪B x, P y⟫ := h (R x) (R y)
    rw [hp]
    abel
  · intro u
    change B (M u) + B.adjoint (M u - M (R (M u))) = N u
    rw [hr, sub_self, map_zero, add_zero]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hk _ (by rw [map_sub, hr, sub_self]) :
      N (R (M u)) - N u = 0)

private theorem regularize (M N : D →ₗ[ℝ] H)
    (h : ∀ u v, ⟪M u, N v⟫ = ⟪N u, M v⟫) :
    ∃ (t : ℝ) (A : Module.End ℝ H), A.IsSymmetric ∧ ∀ u, A (M u + t • N u) = N u := by
  obtain ⟨t, ht⟩ := regular_slope M N h
  refine ⟨t, completion (M + t • N) N ?_ ht⟩
  intro u v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, h u v]

/-- Simultaneous regularization and symmetric completion of a family of
pairs. There is no independence or nondegeneracy hypothesis on the family. -/
theorem regularize_pairs {κ : Type} (x y : κ → H)
    (h : ∀ i j, ⟪x i, y j⟫ = ⟪y i, x j⟫) :
    ∃ (t : ℝ) (A : Module.End ℝ H), A.IsSymmetric ∧ ∀ i, A (x i + t • y i) = y i := by
  let M := Finsupp.linearCombination ℝ x
  let N := Finsupp.linearCombination ℝ y
  have hm (u v : κ →₀ ℝ) : ⟪M u, N v⟫ = ⟪N u, M v⟫ := by
    simp only [M, N, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right, h _ _]
  obtain ⟨t, A, hA, ha⟩ := regularize M N hm
  refine ⟨t, A, hA, fun i => ?_⟩
  simpa only [M, N, Finsupp.linearCombination_single, one_smul] using ha (Finsupp.single i 1)

end Pencils.Chart
