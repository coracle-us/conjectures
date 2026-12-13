import CutFour.PolygonProjection
import CutFour.PolygonClassification

/-! # Connected orthogonal phase pairs on four coordinates

The hypotheses split the analytic input from the geometry. Nonempty fibers and
the absence of a fixed strictly shortest index suffice for any continuous
coefficient map on the four-dimensional phase torus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate

theorem connected_continuous (f : Vec → Vec) (hf : Continuous f)
    (hn : ∀ x ∈ torus, (fiber (f x)).Nonempty)
    (hs : NoFixedShortest f) : IsConnected (pairs f) :=
  connected_of_one_fiber hf hn (preconnected_fiber hf hs)

theorem connected_pairs (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hf : ∀ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) →
      ∃ y : Fin 4 → ℂ, (∀ i, ‖y i‖ = 1) ∧ star (K *ᵥ x) ⬝ᵥ y = 0)
    (hs : ∀ h : Fin 4, ∃ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) ∧
      ∃ i, i ≠ h ∧ ‖(K *ᵥ x) i‖ ≤ ‖(K *ᵥ x) h‖) :
    IsConnected {p : (Fin 4 → ℂ) × (Fin 4 → ℂ) |
      (∀ i, ‖p.1 i‖ = 1) ∧ (∀ i, ‖p.2 i‖ = 1) ∧ star (K *ᵥ p.1) ⬝ᵥ p.2 = 0} := by
  refine connected_continuous (fun x ↦ K *ᵥ x) ?_ hf hs
  apply continuous_pi
  intro i
  change Continuous (fun x : Vec ↦ ∑ j, K i j * x j)
  fun_prop

end CutPolygon
