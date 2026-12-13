import CutFour.ShortGram
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Convex.Combination

/-! # Correlation matrices and paired phase projectors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace

noncomputable section

abbrev I (n : ℕ) := Bool × Fin n

def Paired {n : ℕ} (T : Matrix (I n) (I n) ℂ) : Prop :=
  (∀ i, T i i = 1) ∧
  (∀ i j, T (false,i) (false,j) = T (true,i) (true,j)) ∧
  ∀ i j, T (false,i) (true,i) = T (false,j) (true,j)

def phase {n : ℕ} (s : ℂ) (u : Fin n → ℂ) (p : I n) : ℂ :=
  if p.1 then s * u p.2 else u p.2

def atoms (n : ℕ) : Set (Matrix (I n) (I n) ℂ) :=
  {M | ∃ (s : ℂ) (u : Fin n → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
    M = Matrix.vecMulVec (phase s u) (star (phase s u))}

def ordinaryAtoms (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | ∃ u : Fin n → ℂ, (∀ i, ‖u i‖ = 1) ∧ M = Matrix.vecMulVec u (star u)}

/-- Compactness by realizing the set as the image of a finite product of unit spheres. -/
theorem correlation_compact (J : Type) [Fintype J] :
    IsCompact {M : Matrix J J ℂ | M.PosSemidef ∧ ∀ i, M i i = 1} := by
  classical
  let S : Set (J → EuclideanSpace ℂ J) := {u | ∀ i, u i ∈ Metric.sphere 0 1}
  have hs : IsCompact S := isCompact_pi_infinite fun _ ↦ isCompact_sphere _ _
  have hc : Continuous (fun u : J → EuclideanSpace ℂ J ↦ Matrix.gram ℂ u) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun u : J → EuclideanSpace ℂ J ↦ ⟪u i, u j⟫_ℂ)
    fun_prop
  have he : {M : Matrix J J ℂ | M.PosSemidef ∧ ∀ i, M i i = 1} =
      (fun u : J → EuclideanSpace ℂ J ↦ Matrix.gram ℂ u) '' S := by
    ext M
    constructor
    · rintro ⟨hp, hd⟩
      obtain ⟨W, g, _, hg⟩ := gram_space M hp
      refine ⟨fun i ↦ (g i : EuclideanSpace ℂ J), ?_, ?_⟩
      · intro i
        have hl : ‖g i‖ ^ 2 = 1 := by
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hg, hd]
          rfl
        rw [Metric.mem_sphere, dist_zero_right]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hl)
      · ext i j
        exact (Submodule.coe_inner W (g i) (g j)).symm.trans (hg i j)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Matrix.posSemidef_gram ℂ u, fun i ↦ ?_⟩
      have hi : ‖u i‖ = 1 := by simpa [Metric.mem_sphere] using hu i
      change ⟪u i, u i⟫_ℂ = 1
      simp [inner_self_eq_norm_sq_to_K, hi]
  rw [he]
  exact hs.image hc

end
end CutShort
