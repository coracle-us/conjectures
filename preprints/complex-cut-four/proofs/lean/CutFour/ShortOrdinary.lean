import CutFour.ShortSets

/-!
# Ordinary phase correlations on at most three labels

The compactness argument follows `applications-lean/PhaseHullLower.lean`.
For a rank-one Gram factor we take the conjugate of its only row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

theorem ordinary_extreme {n : ℕ} (h₁ : 1 ≤ n) (h₃ : n ≤ 3) {M : Gram (Fin n)}
    (he : M ∈ (elliptope (Fin n)).extremePoints ℝ) : M ∈ ordinaryAtoms n := by
  have h := extreme_rank he
  rw [Fintype.card_fin] at h
  have hn : M.rank ≠ 0 := by
    intro hz
    obtain ⟨A, hA, _⟩ := full_factor he.1 hz
    let j : Fin n := ⟨0, h₁⟩
    have hj := he.1.2 j
    rw [← hA, Matrix.mul_apply] at hj
    simp at hj
  have hr : M.rank = 1 := by
    have hc : M.rank < 2 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    omega
  obtain ⟨A, hA, _⟩ := full_factor he.1 hr
  let u : Fin n → ℂ := fun i ↦ conj (A 0 i)
  have hu : M = Matrix.vecMulVec u (star u) := by
    ext i j
    simp [← hA, Matrix.mul_apply, Matrix.vecMulVec_apply, u]
  refine ⟨u, fun i ↦ ?_, hu⟩
  have hx : u i * star (u i) = 1 := by
    change Matrix.vecMulVec u (star u) i i = 1
    exact hu ▸ he.1.2 i
  have hs := congrArg norm hx
  simp only [norm_mul, norm_star, norm_one] at hs
  nlinarith [norm_nonneg (u i)]

theorem ordinary {n : ℕ} (h₁ : 1 ≤ n) (h₃ : n ≤ 3) (M : Matrix (Fin n) (Fin n) ℂ)
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    M ∈ convexHull ℝ {N | ∃ u : Fin n → ℂ, (∀ i, ‖u i‖ = 1) ∧
      N = Matrix.vecMulVec u (star u)} := by
  let : LocallyConvexSpace ℝ (Gram (Fin n)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → ℂ))
  have hs : (elliptope (Fin n)).extremePoints ℝ ⊆ ordinaryAtoms n :=
    fun _ h ↦ ordinary_extreme h₁ h₃ h
  have hm : M ∈ elliptope (Fin n) := ⟨hp, hd⟩
  have hc : IsCompact (elliptope (Fin n)) := correlation_compact _
  rw [← closure_convexHull_extremePoints hc (convex_elliptope (Fin n))] at hm
  exact closure_minimal (convexHull_mono hs) (compact_hull (ordinaryAtoms_compact n)).isClosed hm

end
end CutShort
