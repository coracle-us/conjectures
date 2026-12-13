import TwoPoint.Additive

/-! A single missing bracket satisfies a quadratic and determines the projective point. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


open Hypertree.Block17

variable {V U : Configuration (Fin 17)}

theorem edge_values (h : SameEdges triples P V) :
    br V 0 5 = 2 ∧ br V 0 9 = 4 ∧ br V 1 5 = 4 ∧ br V 1 9 = 2 ∧ br V 4 12 = -17 := by
  have he (t : Fin 15) (i j : Fin 17)
      (hm : i ∈ (triples t).vertices ∧ j ∈ (triples t).vertices) :
      br V i j = (minor 3 i j : ℂ) / 12 :=
    (in_triple h t i j hm.1 hm.2).trans (br_P _ _)
  have hm : minor 3 0 5 = 24 ∧ minor 3 0 9 = 48 ∧ minor 3 1 5 = 48 ∧
      minor 3 1 9 = 24 ∧ minor 3 4 12 = -204 := by decide +kernel
  rw [he 0 0 5 (by decide), he 1 0 9 (by decide), he 3 1 5 (by decide),
    he 4 1 9 (by decide), he 10 4 12 (by decide)]
  norm_num [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]

theorem line (h : SameEdges triples P V) :
    br V 5 9 = br V 0 1 - 7 := by
  obtain ⟨h05, h09, h15, _, h412⟩ := edge_values h
  have h4 : br V 4 12 = br V 5 12 - br V 0 12 := by
    rw [br_swap V 4 12, (adds h 12).four, br_swap V 12 5, br_swap V 12 0]
    ring
  rw [(adds h 5).twelve, (adds h 0).twelve, br_swap V 5 1, br_swap V 5 0, br_self,
    h05, h09, h15, h412] at h4
  linear_combination -h4

theorem quadratic (h : SameEdges triples P V) :
    (br V 0 1 - 4) * (br V 0 1 - 3) = 0 := by
  obtain ⟨h05, h09, h15, h19, _⟩ := edge_values h
  have he := plucker V 0 1 5 9
  rw [line h, h05, h09, h15, h19] at he
  linear_combination he

theorem determined (h : SameEdges triples P V) (g : SameEdges triples P U)
    (he : br V 0 1 = br U 0 1) : point V = point U := by
  obtain ⟨v05, v09, v15, v19, _⟩ := edge_values h
  obtain ⟨u05, u09, u15, u19, _⟩ := edge_values g
  refine reconstruct (a := 0) (b := 1) (by decide) ?_ ?_
  · exact (adds h 0).determined (adds g 0) (by simp) he
      (v05.trans u05.symm) (v09.trans u09.symm)
  · exact (adds h 1).determined (adds g 1) (by rw [br_swap V, br_swap U, he]) (by simp)
      (v15.trans u15.symm) (v19.trans u19.symm)

theorem bracket_P : br P 0 1 = 4 := by
  rw [br_P, show minor 3 0 1 = 48 by decide +kernel]
  norm_num

theorem bracket_Q : br Q 0 1 = 3 := by
  rw [br_Q, show minor 4 0 1 = 36 by decide +kernel]
  norm_num

theorem fixed_edges (h : SameEdges triples P V) : point V = point P ∨ point V = point Q := by
  rcases mul_eq_zero.mp (quadratic h) with e | e
  · exact Or.inl (determined h (U := P) (fun _ ↦ rfl) ((sub_eq_zero.mp e).trans bracket_P.symm))
  · exact Or.inr (determined h same ((sub_eq_zero.mp e).trans bracket_Q.symm))

end TwoPoint
