import CutFour.ContactConnected
import CutFour.ContactGraph

/-! # Unit contact after deleting one coordinate from a three-pair lifting

Only the four-row convex-hull decomposition is an input from the short-block
theorem. There is no constraint on the fifth row beyond positivity and the
normalization of its diagonal entry.
-/

open CutShort
open scoped Matrix ComplexOrder

namespace CutContact

/-- An intermediate value gives a unit output for the graph functional. -/
theorem unit_output (G : Matrix (I 2) (I 2) ℂ) (hh : G.IsHermitian) (ht : Paired G)
    (hr : 3 ≤ G.rank) (hc : G ∈ convexHull ℝ (atoms 2))
    (R : I 2 → ℂ) (hR : R ⬝ᵥ G *ᵥ star R = 1) :
    ∃ w ∈ supported G, ‖R ⬝ᵥ w‖ = 1 := by
  have h := supported_connected G hh ht hr
  obtain ⟨⟨u, hu, hle⟩, ⟨v, hv, hge⟩⟩ := mean_bounds G hc R
  rw [hR, Complex.one_re] at hle hge
  have hcont : Continuous (fun w : I 2 → ℂ ↦ ‖R ⬝ᵥ w‖ ^ 2) := by
    unfold dotProduct
    fun_prop
  obtain ⟨w, hw, he⟩ := h.isPreconnected.intermediate_value hu hv hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (‖R ⬝ᵥ u‖ ^ 2) (‖R ⬝ᵥ v‖ ^ 2) from ⟨hle,hge⟩)
  exact ⟨w, hw, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)⟩

/-- Five-coordinate contact. The missing coordinate is indexed by none.
In the constrained case, Hermitian symmetry already suffices to lift the
principal block by the graph of one linear functional. -/
theorem contact (D : Matrix (Option (I 2)) (Option (I 2)) ℂ) (hp : D.PosSemidef)
    (hd : ∀ i, D i i = 1) (ht : Paired (D.submatrix some some)) (hr : 3 ≤ D.rank)
    (hc : D.submatrix some some ∈ convexHull ℝ (atoms 2)) :
    ∃ (s η : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      (fun p : Option (I 2) => p.elim η (phase s u)) ∈ LinearMap.range D.mulVecLin := by
  by_cases h : Pi.single none (1 : ℂ) ∈ LinearMap.range D.mulVecLin
  · obtain ⟨_, ⟨hw, s, u, hs, hu, rfl⟩, _⟩ := (mean_bounds _ hc 0).1
    exact ⟨s, 1, u, hs, norm_one, hu, free_lift D h _ hw 1⟩
  · obtain ⟨hr', R, hR, hgraph⟩ := graph_lift D hp.isHermitian h
    obtain ⟨_, ⟨hw, s, u, hs, hu, rfl⟩, he⟩ := unit_output _ (hp.isHermitian.submatrix some) ht
      (hr.trans hr') hc R (hR.trans (hd none))
    exact ⟨s, R ⬝ᵥ phase s u, u, hs, he, hu, hgraph _ hw⟩

end CutContact
