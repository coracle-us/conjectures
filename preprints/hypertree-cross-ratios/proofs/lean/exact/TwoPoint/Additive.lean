import TwoPoint.Anchors

/-! The four anchor labels 0, 1, 5 and 9 determine every additive row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


open Hypertree.Block17

def Adds (u : Fin 17 → ℂ) : Prop :=
  ∀ t, u (triples t).c = u (triples t).a + u (triples t).b

theorem add_test : ∀ t, (triples t).a ≠ (triples t).b ∧
    minor 3 (triples t).a (triples t).c = minor 3 (triples t).a (triples t).b ∧
    minor 3 (triples t).b (triples t).c = -minor 3 (triples t).a (triples t).b := by
  decide +kernel

theorem adds {V : Configuration (Fin 17)} (h : SameEdges triples P V) (i : Fin 17) :
    Adds (br V i) := by
  intro t
  obtain ⟨hab, hac, hbc⟩ := add_test t
  have ha : (triples t).a ∈ (triples t).vertices := by simp [Triple.vertices]
  have hb : (triples t).b ∈ (triples t).vertices := by simp [Triple.vertices]
  have hc : (triples t).c ∈ (triples t).vertices := by simp [Triple.vertices]
  refine add_of_edges hab ?_ ?_ i
  · rw [in_triple h t _ _ ha hc, in_triple h t _ _ ha hb, br_P, br_P, hac]
  · rw [in_triple h t _ _ hb hc, in_triple h t _ _ ha hb, br_P, br_P, hbc, Int.cast_neg,
      neg_div]

variable {u v : Fin 17 → ℂ}

theorem Adds.two (h : Adds u) : u 2 = u 1 + u 0 := by
  have e0 : u 5 = u 0 + u 4 := h 0
  have e2 : u 14 = u 0 + u 13 := h 2
  have e4 : u 11 = u 1 + u 9 := h 4
  have e5 : u 15 = u 1 + u 14 := h 5
  have e6 : u 5 = u 2 + u 3 := h 6
  have e7 : u 12 = u 2 + u 9 := h 7
  have e9 : u 13 = u 3 + u 11 := h 9
  have e10 : u 15 = u 4 + u 12 := h 10
  linear_combination (e0 + e2 + e4 + e5 - e6 - e7 + e9 - e10) / 2

theorem Adds.four (h : Adds u) : u 4 = u 5 - u 0 := by
  have e : u 5 = u 0 + u 4 := h 0
  linear_combination -e

theorem Adds.twelve (h : Adds u) : u 12 = u 9 + u 1 + u 0 := by
  have e : u 12 = u 2 + u 9 := h 7
  linear_combination e + h.two

theorem Adds.zero (h : Adds u) (h0 : u 0 = 0) (h1 : u 1 = 0) (h5 : u 5 = 0) (h9 : u 9 = 0) :
    u = 0 := by
  have h2 := h.two.trans (by rw [h0, h1, add_zero])
  have h3 : u 3 = 0 := by
    have e : u 5 = u 2 + u 3 := h 6
    linear_combination h5 - h2 - e
  have h4 := h.four.trans (by rw [h5, h0, sub_self])
  have h7 : u 7 = 0 := by rw [show u 7 = u 1 + u 5 from h 3, h1, h5, add_zero]
  have h10 : u 10 = 0 := by rw [show u 10 = u 0 + u 9 from h 1, h0, h9, add_zero]
  have h11 : u 11 = 0 := by rw [show u 11 = u 1 + u 9 from h 4, h1, h9, add_zero]
  have h12 : u 12 = 0 := by rw [show u 12 = u 2 + u 9 from h 7, h2, h9, add_zero]
  have h13 : u 13 = 0 := by rw [show u 13 = u 3 + u 11 from h 9, h3, h11, add_zero]
  have h14 : u 14 = 0 := by rw [show u 14 = u 0 + u 13 from h 2, h0, h13, add_zero]
  have h15 : u 15 = 0 := by rw [show u 15 = u 1 + u 14 from h 5, h1, h14, add_zero]
  have h16 : u 16 = 0 := by rw [show u 16 = u 2 + u 14 from h 8, h2, h14, add_zero]
  have h6 : u 6 = 0 := by
    have e : u 15 = u 6 + u 10 := h 12
    linear_combination h15 - h10 - e
  have h8 : u 8 = 0 := by
    have e : u 11 = u 6 + u 8 := h 11
    linear_combination h11 - h6 - e
  funext i
  fin_cases i <;> assumption

theorem Adds.determined (h : Adds u) (g : Adds v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h5 : u 5 = v 5) (h9 : u 9 = v 9) : u = v := by
  have diff : Adds (u - v) := by
    intro t
    simp only [Pi.sub_apply, h t, g t]
    ring
  exact sub_eq_zero.mp (diff.zero (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1)
    (sub_eq_zero.mpr h5) (sub_eq_zero.mpr h9))

end TwoPoint
