import CutFour.ExampleAlternative

/-! # A rank-four extreme lift with a four-atom projection -/

open CutShort
open scoped ComplexOrder

namespace CutExample

theorem rank_four_extreme :
    T ∈ ({M : Matrix (I 3) (I 3) ℂ | M.PosSemidef ∧ Paired M} : Set Six).extremePoints ℝ ∧
    T.rank = 4 ∧ (T.submatrix pick pick).rank = 4 ∧
    (∀ r i, ‖vertex r i‖ = 1) ∧
    T.submatrix pick pick = ∑ r : Bool × Bool,
      (1 / 4 : ℝ) • Matrix.vecMulVec (vertex r) (star (vertex r)) :=
  ⟨T_extreme, T_rank, projection_rank, vertex_unit, projection_mix⟩

theorem rank_three_bound_false :
    ¬ ∀ M ∈ ({X : Six | X.PosSemidef ∧ Paired X} : Set Six).extremePoints ℝ, M.rank ≤ 3 := by
  intro h
  have hr := h T T_extreme
  rw [T_rank] at hr
  omega

theorem different_lifts :
    T ∉ convexHull ℝ (atoms 3) ∧ alternative ∈ convexHull ℝ (atoms 3) ∧
    alternative ≠ T ∧ alternative.submatrix pick pick = T.submatrix pick pick ∧
    T.submatrix pick pick ∈ convexHull ℝ (ordinaryAtoms 4) :=
  ⟨T_not_in_hull, alternative_mem, alternative_ne, alternative_projection, projection_mem⟩

end CutExample
