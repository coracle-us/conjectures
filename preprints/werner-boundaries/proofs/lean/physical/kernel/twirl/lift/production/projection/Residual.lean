import Coordinates

/-! # Orthogonal residuals as bounded one-coordinate families -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Projection
variable {ι β J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] {q i j : ι}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  {S : Finset ι} {π : Setoid ι} {f : ι → ι} {w : ι → J} {R : ℝ}

abbrev Axis (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℂ J] :=
  Fin (Module.finrank ℂ J)

def remainder (T : Local S →ₗᵢ[ℂ] J) (a : Axis J) (w : ι → J) (i : ι) : ℂ :=
  (stdOrthonormalBasis ℂ J).repr (leftover T (w i)) a

omit [Fintype ι] [DecidableEq ι] in
theorem gram_split (T : Local S →ₗᵢ[ℂ] J) (w : ι → J) :
    gramOf w = gramOf (pull T ∘ w) + ∑ a : Axis J, gramOf (remainder T a w) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,gramOf,Matrix.of_apply,Function.comp_apply]
  rw [split_inner T,← (stdOrthonormalBasis ℂ J).repr.inner_map_map (leftover T (w i)),
    PiLp.inner_apply]
  rfl

omit [DecidableEq ι] in
theorem residual_sum (T : Local S →ₗᵢ[ℂ] J) (hw : ∑ i, w i = 0) (a : Axis J) :
    ∑ i, remainder T a w i = 0 := by
  simp only [remainder,OrthonormalBasis.repr_apply_apply,← inner_sum,← map_sum,hw,map_zero,
    inner_zero_right]

omit [Fintype ι] [DecidableEq ι] in
theorem residual_zero {T : Local S →ₗᵢ[ℂ] J} (ht : ∀ s : S, T (pull T (w s.val)) = w s.val)
    (a : Axis J) (s : S) : remainder T a w s.val = 0 := by
  simp [remainder,leftover_apply,ht]

omit [Fintype ι] [DecidableEq ι] in
theorem residual_bound (T : Local S →ₗᵢ[ℂ] J) (a : Axis J) (w : ι → J) (i : ι) :
    ‖remainder T a w i‖ ≤ 2 * ‖w i‖ := by
  exact (PiLp.norm_apply_le _ _).trans (((stdOrthonormalBasis ℂ J).repr.norm_map _).le.trans
    (leftover_bound T (w i)))

theorem rank_one (e : Others q ≃ Levels S) (hf : Partners π S f) (s : S) {v : ι → ℂ}
    (hR : 1 ≤ R) (hv : ∑ i, v i = 0) (hs : ∀ a : S, v a.val = 0)
    (hb : ∀ i, ‖v i‖ ≤ R) :
    ∃ X ∈ tested (Levels S) {π}, Y X = gramOf v ∧ X.trace.re ≤ capacity π e f R ^ 2 := by
  let u := rowVector (1 : Mat S) s
  let y := fun i => v i • u
  have hu : ‖u‖ = 1 := row_unit _
  have hy : ∑ i, y i = 0 := by
    unfold y
    rw [← Finset.sum_smul,hv,zero_smul]
  have hp : ∀ a : S, ∃ c : ℂ, y a = c • rowVector (1 : Mat S) a :=
    fun a => ⟨0,by simp [y,hs]⟩
  have hb' : ∀ i, ‖y i‖ ≤ R := fun i => by unfold y; rw [norm_smul,hu,mul_one]; exact hb i
  obtain ⟨X,hx,hY,hx'⟩ := gram_production e hf (by simp) hy hp (fun a => (row_unit a).le.trans hR) hb'
  exact ⟨X,hx,hY.trans (gram_scalar hu v),by simpa using hx'⟩

theorem residual_operator (e : Others q ≃ Levels S) (hf : Partners π S f) (s : S)
    (hR : 1 ≤ R) (hw : ∑ i, w i = 0) (hb : ∀ i, 2 * ‖w i‖ ≤ R) {T : Local S →ₗᵢ[ℂ] J}
    (ht : ∀ s : S, T (pull T (w s.val)) = w s.val) :
    ∃ X ∈ tested (Levels S) {π}, Y X = ∑ a : Axis J, gramOf (remainder T a w) ∧
      X.trace.re ≤ Module.finrank ℂ J * capacity π e f R ^ 2 := by
  choose X hx hY hb' using fun a =>
    rank_one e hf s hR (residual_sum T hw a) (residual_zero ht a)
      (fun i => (residual_bound T a w i).trans (hb i))
  refine ⟨∑ a, X a,Submodule.sum_mem _ (fun a _ => hx a),?_,?_⟩
  · change Ymap ι _ (∑ a, X a) = _
    rw [map_sum]
    exact sum_congr rfl (fun a _ => hY a)
  rw [trace_sum,Complex.re_sum]
  exact (sum_le_sum (s := univ) (fun a _ => hb' a)).trans
    (by simp [Axis])

end WBBoundary.Projection
