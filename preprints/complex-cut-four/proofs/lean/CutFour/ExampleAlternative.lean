import CutFour.ExampleProjection
import CutFour.ExampleRange

/-! The original lift is outside the paired phase hull, while a lift in the
phase hull has the very same projection. -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

private theorem hull_feasible : convexHull ℝ (atoms 3) ⊆ {M : Six | M.PosSemidef ∧ Paired M} := by
  apply convexHull_min
  · rintro _ ⟨s,u,hs,hu,rfl⟩
    exact ⟨Matrix.posSemidef_vecMulVec_self_star _, phase_paired hs hu⟩
  · intro X hX Y hY a b ha hb hab
    refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_, ?_, ?_⟩
    · intro i
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hX.2.1, hY.2.1,
        ← add_smul, hab, one_smul]
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, hX.2.2.1 i j, hY.2.2.1 i j]
    · intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, hX.2.2.2 i j, hY.2.2.2 i j]

theorem T_not_in_hull : T ∉ convexHull ℝ (atoms 3) := by
  intro h
  have he : T ∈ (convexHull ℝ (atoms 3)).extremePoints ℝ :=
    ⟨h, fun _ hx _ hy hs ↦ T_extreme.2 (hull_feasible hx) (hull_feasible hy) hs⟩
  obtain ⟨s,u,_,_,hT⟩ := extremePoints_convexHull_subset he
  have hr := T_rank
  rw [hT] at hr
  have := Matrix.rank_vecMulVec_le (phase s u) (star (phase s u))
  omega

def completion (r : Bool × Bool) : I 3 → ℂ :=
  phase (vertex r 3) (fun i ↦ vertex r i.castSucc)

theorem completion_pick (r : Bool × Bool) (i : Fin 4) : completion r (pick i) = vertex r i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change vertex r 3 * 1 = vertex r 3
    rw [mul_one]

def alternative : Six :=
  ∑ r : Bool × Bool, (1 / 4 : ℝ) • Matrix.vecMulVec (completion r) (star (completion r))

theorem alternative_mem : alternative ∈ convexHull ℝ (atoms 3) := by
  refine mem_convexHull_of_exists_fintype (fun _ : Bool × Bool ↦ (1 / 4 : ℝ))
    (fun r ↦ Matrix.vecMulVec (completion r) (star (completion r))) (fun _ ↦ by norm_num)
    (by norm_num) ?_ rfl
  intro r
  exact ⟨vertex r 3, fun i ↦ vertex r i.castSucc, vertex_unit r 3,
    fun i ↦ vertex_unit r i.castSucc, rfl⟩

theorem alternative_feasible : alternative.PosSemidef ∧ Paired alternative :=
  hull_feasible alternative_mem

theorem alternative_ne : alternative ≠ T := fun h ↦ T_not_in_hull (h ▸ alternative_mem)

theorem alternative_projection : alternative.submatrix pick pick = projection := by
  rw [projection_mix]
  ext i j : 1
  simp only [alternative, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, completion_pick, projector]

end
end CutExample
