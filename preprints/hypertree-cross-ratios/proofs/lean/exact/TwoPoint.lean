import TwoPoint.Tree
import TwoPoint.Normalize
import TwoPoint.Quadratic
import Mathlib.Data.Set.Card

/-! The full complex fiber has precisely the two displayed rational points. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace TwoPoint
open Hypertree Hypertree.Block17

def fiber : Set (Moduli (Fin 17)) :=
  {z | phi triples z = phi triples (point P)}

theorem membership (z : Moduli (Fin 17)) :
    phi triples z = phi triples (point P) ↔ z = point P ∨ z = point Q := by
  constructor
  · intro h
    obtain ⟨V, rfl, hv⟩ := (gauge17.representative P z).mp h
    exact fixed_edges hv
  · rintro (rfl | rfl)
    · rfl
    · exact all_balanced.symm

theorem fiber_eq : fiber = {point P, point Q} := by
  ext z
  simp only [fiber, Set.mem_ofPred_eq, membership, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem count : fiber.ncard = 2 := by
  rw [fiber_eq, Set.ncard_pair distinct_points]

theorem rational_points {z : Moduli (Fin 17)} (hz : z ∈ fiber) :
    ∃ V : Configuration (Fin 17), V.rational ∧ z = point V := by
  rcases (membership z).mp hz with h | h
  · exact ⟨P, candidate_rational 3 _, h⟩
  · exact ⟨Q, candidate_rational 4 _, h⟩

theorem nonzero_values (z : Moduli (Fin 17)) (u : Lattice triples) :
    phi triples z u ≠ 0 := by
  refine Quotient.inductionOn z ?_
  exact fun V ↦ monomial_nonzero V u.val

theorem exact_fiber :
    Irreducible triples ∧ P.rational ∧ Q.rational ∧ point P ≠ point Q ∧
    {z | phi triples z = phi triples (point P)} = {point P, point Q} ∧
    {z | phi triples z = phi triples (point P)}.ncard = 2 ∧
    ¬Function.Injective (phi triples) :=
  ⟨irreducible, candidate_rational 3 _, candidate_rational 4 _, distinct_points,
    fiber_eq, count, noninjective⟩

end TwoPoint
