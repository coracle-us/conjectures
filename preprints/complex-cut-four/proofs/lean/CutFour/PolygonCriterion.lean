import CutFour.PolygonCoordinates

/-! # The four-edge polygon criterion, including zero edges -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

theorem polygon_necessary (p : Vec) (h : (fiber p).Nonempty) (i : Fin 4) :
    ‖p i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖p j‖ := by
  obtain ⟨x,hx,he⟩ := h
  let f (j : Fin 4) := star (p j) * x j
  have hn (j) : ‖f j‖ = ‖p j‖ := by simp [f, hx j]
  have hsum : (∑ j, f j) = 0 := he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hneg : ∑ j ∈ Finset.univ.erase i, f j = -(f i) := eq_neg_of_add_eq_zero_left hsum
  calc
    _ = ‖∑ j ∈ Finset.univ.erase i, f j‖ := by rw [hneg, norm_neg, hn]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖f j‖ := norm_sum_le _ _
    _ = _ := by simp only [hn]

theorem enough_room (p : Vec)
    (h : ∀ i, ‖p i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖p j‖) :
    low (right (order p) p) ≤ high (left (order p) p) := by
  rw [right_low]
  simp only [high, left, Complex.norm_conj]
  have he := Finset.sum_erase_add Finset.univ (fun j ↦ ‖p j‖)
    (Finset.mem_univ (order p 3))
  conv_rhs at he => rw [← Equiv.sum_comp (order p) (fun j ↦ ‖p j‖), Fin.sum_univ_four]
  linarith [h (order p 3)]

theorem max_left_meets (a b : Pair) (h₁ : low b ≤ high a) (h₂ : high a ≤ high b) :
    (closedQuad a b).Nonempty := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := parallel a
  have he : ‖total a x‖ = high a := by
    rw [total, hx₁, hx₂, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), high]
  obtain ⟨y,hy,hey⟩ := triangle_exists b (total a x) (h₁.trans_eq he.symm) (he.trans_le h₂)
  exact ⟨(x,y), ⟨hx,hy⟩, hey.symm⟩

theorem polygon_iff (p : Fin 4 → ℂ) :
    (∃ y : Fin 4 → ℂ, (∀ i, ‖y i‖ = 1) ∧ star p ⬝ᵥ y = 0) ↔
    ∀ i, ‖p i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖p j‖ := by
  refine ⟨polygon_necessary p, ?_⟩
  intro h
  change (fiber p).Nonempty
  rw [fiber_image (order p)]
  exact (max_left_meets _ _ (enough_room p h) (high_order p)).image _

end
end CutPolygon
