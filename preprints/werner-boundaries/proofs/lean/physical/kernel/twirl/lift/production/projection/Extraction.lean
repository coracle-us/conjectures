import Residual

/-! # A fixed family of measurements gives a lower bound on singleton volume -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

abbrev Tests (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℂ J] (S : Finset ι) :=
  S → J →ₗ[ℂ] ℂ

def samples (A : Tests J S) (w : ι → J) : Mat S := Matrix.of fun i j => A j (w i.val)

def restriction (A : Tests J S) (T : Local S →ₗᵢ[ℂ] J) : Mat S :=
  Matrix.of fun i j => A j (T (rowVector (1 : Mat S) i))

def scale (A : Tests J S) : ℝ :=
  ∑ _ : Perm S, ∏ j : S, ‖(A j).toContinuousLinearMap‖

omit [Fintype ι] [FiniteDimensional ℂ J] in
theorem samples_independent {A : Tests J S} (h : (samples A w).det ≠ 0) :
    IndependentOn w S := by
  apply LinearIndependent.of_comp (LinearMap.pi A)
  exact Matrix.linearIndependent_rows_of_det_ne_zero h

omit [Fintype ι] in
theorem unit_expansion (x : Local S) : ∑ a, x a • rowVector (1 : Mat S) a = x := by
  let L := WithLp.linearEquiv 2 ℂ (S → ℂ)
  apply L.injective
  rw [map_sum]
  funext s
  simp [L,rowVector,Finset.sum_apply,Matrix.one_apply]

omit [Fintype ι] in
theorem samples_factor (A : Tests J S) {T : Local S →ₗᵢ[ℂ] J}
    (ht : ∀ s : S, T (pull T (w s.val)) = w s.val) :
    samples A w = rows S (pull T ∘ w) * restriction A T := by
  ext i j
  have he := congrArg (fun x => A j (T x)) (unit_expansion (pull T (w i.val)))
  simp only [map_sum,map_smul,smul_eq_mul,ht] at he
  exact he.symm

omit [Fintype ι] in
theorem restriction_bound (A : Tests J S) (T : Local S →ₗᵢ[ℂ] J) :
    ‖(restriction A T).det‖ ≤ scale A := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans (sum_le_sum (fun σ _ => ?_))
  change ‖sgn σ * _‖ ≤ _
  rw [norm_mul,sign_norm,one_mul,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  have he := (A j).toContinuousLinearMap.le_opNorm (T (rowVector (1 : Mat S) (σ j)))
  rw [T.norm_map,row_unit,mul_one] at he
  exact he

omit [Fintype ι] in
theorem volume_bound (A : Tests J S) {T : Local S →ₗᵢ[ℂ] J}
    (ht : ∀ s : S, T (pull T (w s.val)) = w s.val) :
    ‖(samples A w).det‖^2 ≤ ‖(rows S (pull T ∘ w)).det‖^2 * scale A ^ 2 := by
  rw [samples_factor A ht,Matrix.det_mul,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (restriction_bound _ _) _) (sq_nonneg _)

end WBBoundary.Projection
