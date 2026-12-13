import CutFour.Dual
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

/-- Hermitian positive semidefinite block Toeplitz matrices with three pairs. -/
def feasible : Set Big := {T | T.PosSemidef ∧ Paired T}

/-- The four-label continuous complex cut body. -/
def cut : Set Out := convexHull ℝ (ordinaryAtoms 4)

theorem project_mem {T : Big} (hp : T.PosSemidef) (ht : Paired T) : project T ∈ cut := by
  let : LocallyConvexSpace ℝ Out :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 4 → Fin 4 → ℂ))
  by_contra hn
  obtain ⟨g,c,hg,hs⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (compact_hull (ordinaryAtoms_compact 4)).isClosed hn
  let f := g.toLinearMap
  have he : Set.Nonempty feasible := ⟨T,hp,ht⟩
  obtain ⟨X,hX,hmin⟩ := (paired_compact 3).exists_isMinOn he
    (f := f.comp project) (LinearMap.continuous_of_finiteDimensional _).continuousOn
  have h : Least f X := fun _ ha hb => hmin ⟨ha,hb⟩
  obtain ⟨A,hA,ha⟩ := optimal_atom f hX.1 hX.2 h
  have hlu : c < f A := hs _ (subset_convexHull ℝ _ hA)
  rw [ha] at hlu
  exact (not_lt_of_ge ((h T hp ht).trans hg.le)) hlu

theorem completes {v : Fin 4 → ℂ} (h : ∀ i, ‖v i‖ = 1) :
    ∃ s : ℂ, ∃ u : N → ℂ, ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ phase s u ∘ pick = v := by
  have hn : v 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  refine ⟨v 3 / v 0, ![v 0, v 1, v 2], ?_, ?_, ?_⟩
  · rw [norm_div,h,h,div_one]
  · intro i; fin_cases i <;> simp [h]
  · funext i
    fin_cases i <;> simp [phase,pick]
    exact div_mul_cancel₀ _ hn

theorem atoms_image : ordinaryAtoms 4 ⊆ project '' feasible := by
  rintro M ⟨v,h,rfl⟩
  obtain ⟨s,u,hs,hu,rfl⟩ := completes h
  exact ⟨atom (phase s u),⟨atom_psd _,atom_paired hs hu⟩,rfl⟩

theorem paired_exact : project '' feasible = cut := by
  apply Set.Subset.antisymm
  · rintro _ ⟨T,⟨hp,ht⟩,rfl⟩
    exact project_mem hp ht
  · exact convexHull_min atoms_image ((paired_convex 3).linear_image project)

end CutFour

