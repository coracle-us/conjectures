import WBProduction

/-! # Projecting onto a prescribed singleton span -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

def IndependentOn (w : ι → J) (S : Finset ι) : Prop :=
  LinearIndependent ℂ (fun s : S => w s.val)

def pull (T : Local β →ₗᵢ[ℂ] J) : J →ₗ[ℂ] Local β := LinearMap.adjoint T.toLinearMap

def leftover (T : Local β →ₗᵢ[ℂ] J) : J →ₗ[ℂ] J :=
  LinearMap.id - T.toLinearMap.comp (pull T)

theorem pull_left (T : Local β →ₗᵢ[ℂ] J) (x : Local β) : pull T (T x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [pull,LinearMap.adjoint_inner_right]
  exact T.inner_map_map y x

theorem pull_bound (T : Local β →ₗᵢ[ℂ] J) (x : J) : ‖pull T x‖ ≤ ‖x‖ := by
  let v := pull T x
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  calc
    ‖v‖ * ‖pull T x‖ = ‖inner ℂ v v‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
    _ = ‖inner ℂ (T v) x‖ := congrArg norm (LinearMap.adjoint_inner_right T.toLinearMap v x)
    _ ≤ ‖T v‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = _ := by rw [T.norm_map]

theorem leftover_apply (T : Local β →ₗᵢ[ℂ] J) (x : J) :
    leftover T x = x - T (pull T x) := rfl

theorem leftover_bound (T : Local β →ₗᵢ[ℂ] J) (x : J) : ‖leftover T x‖ ≤ 2 * ‖x‖ := by
  rw [leftover_apply,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [T.norm_map]; exact pull_bound _ _

theorem split_inner (T : Local β →ₗᵢ[ℂ] J) (x y : J) :
    inner ℂ x y = inner ℂ (pull T x) (pull T y) + inner ℂ (leftover T x) (leftover T y) := by
  have h1 : inner ℂ x (T (pull T y)) = inner ℂ (pull T x) (pull T y) :=
    (LinearMap.adjoint_inner_left T.toLinearMap _ _).symm
  have h2 : inner ℂ (T (pull T x)) y = inner ℂ (pull T x) (pull T y) :=
    (LinearMap.adjoint_inner_right T.toLinearMap _ _).symm
  rw [leftover_apply,leftover_apply,inner_sub_left,inner_sub_right,inner_sub_right,
    h1,h2,T.inner_map_map]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem exists_frame (hi : IndependentOn w S) :
    ∃ T : Local S →ₗᵢ[ℂ] J, ∀ s : S, T (pull T (w s.val)) = w s.val := by
  let V := Submodule.span ℂ (Set.range (fun s : S => w s.val))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = Module.finrank ℂ V
    from (finrank_span_eq_card hi).symm)).symm
  let b := (stdOrthonormalBasis ℂ V).reindex e
  let T := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨T,fun s => ?_⟩
  let u : V := ⟨w s.val,Submodule.subset_span ⟨s,rfl⟩⟩
  have ht : T (b.repr u) = w s.val := by
    change (b.repr.symm (b.repr u)).val = w s.val
    rw [b.repr.symm_apply_apply]
  rw [← ht,pull_left]

omit [Fintype ι] in
theorem projected_determinant (hi : IndependentOn w S) {T : Local S →ₗᵢ[ℂ] J}
    (ht : ∀ s : S, T (pull T (w s.val)) = w s.val) :
    (rows S (pull T ∘ w)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  let e := (EuclideanSpace.equiv S ℂ).symm.toLinearEquiv
  apply LinearIndependent.of_comp (T.toLinearMap.comp e.toLinearMap)
  have he : T.toLinearMap.comp e.toLinearMap ∘ (rows S (pull T ∘ w)).row =
      (fun s : S => w s.val) := by funext s; exact ht s
  rw [he]
  exact hi

end WBBoundary.Projection
