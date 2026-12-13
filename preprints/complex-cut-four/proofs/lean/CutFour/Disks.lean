import CutFour.DisksDegenerate
import CutFour.DisksUnique

/-! # Five-label completion, disk membership and the rank at external tangency -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder

theorem tangent_unique {C : Out} (hp : C.PosDef) (hc : ∀ i, C i i = 1)
    (he : ‖g C * h C / (B C : ℂ) - k C * l C / (D₀ C : ℂ)‖ =
      Real.sqrt (d₁ C * d₂ C) / B C + Real.sqrt (d₃ C * d₄ C) / D₀ C) :
    (∃! D, Completes C D) ∧ ∀ D, Completes C D → D.rank = 3 := by
  obtain ⟨⟨D,hd⟩,hn⟩ := (tangent_iff hp hc).mpr he
  exact ⟨⟨D,hd,fun _ h ↦ boundary_unique hp hc hn h hd⟩,fun _ h ↦ boundary_rank hp hc hn h⟩

end CutDisks
