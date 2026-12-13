import TwoPoint.Lattice

/-! Explicit integral gauge for the 17-label graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


open Hypertree.Block17

theorem edge17 (i j : Fin 17) (t : Fin 15)
    (h : i ≠ j ∧ i ∈ (triples t).vertices ∧ j ∈ (triples t).vertices) :
    Liftable triples (unit i + unit j) :=
  Liftable.adjacent h.1 t h.2.1 h.2.2

theorem gauge17 : Gauge triples 0 := by
  have c := Liftable.triangle (edge17 0 4 0 (by decide)) (edge17 0 5 0 (by decide))
    (edge17 4 5 0 (by decide))
  have p0 := Liftable.self triples 0
  have p4 := c.step p0 (edge17 0 4 0 (by decide))
  have p5 := c.step p0 (edge17 0 5 0 (by decide))
  have p9 := c.step p0 (edge17 0 9 1 (by decide))
  have p10 := c.step p0 (edge17 0 10 1 (by decide))
  have p13 := c.step p0 (edge17 0 13 2 (by decide))
  have p14 := c.step p0 (edge17 0 14 2 (by decide))
  have p12 := c.step p4 (edge17 4 12 10 (by decide))
  have p15 := c.step p4 (edge17 4 15 10 (by decide))
  have p1 := c.step p5 (edge17 5 1 3 (by decide))
  have p7 := c.step p5 (edge17 5 7 3 (by decide))
  have p2 := c.step p5 (edge17 5 2 6 (by decide))
  have p3 := c.step p5 (edge17 5 3 6 (by decide))
  have p11 := c.step p9 (edge17 9 11 4 (by decide))
  have p6 := c.step p10 (edge17 10 6 12 (by decide))
  have p16 := c.step p10 (edge17 10 16 13 (by decide))
  have p8 := c.step p12 (edge17 12 8 14 (by decide))
  refine ⟨c, ?_⟩
  intro i
  fin_cases i <;> assumption

end TwoPoint
