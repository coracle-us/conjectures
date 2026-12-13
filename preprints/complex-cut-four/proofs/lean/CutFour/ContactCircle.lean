import CutFour.ShortModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Clopen

/-! The projection of the contact equation to its first circle has connected fibres. -/

open scoped ComplexConjugate

namespace CutContact

/-- One equation on two circles. The second phase is either forced or free.
Compactness makes projection a quotient map, including at the exceptional fibres. -/
theorem connected_equation (A B : Circle → ℂ) (hA : Continuous A) (hB : Continuous B)
    (hnorm : ∀ x, ‖A x‖ = ‖B x‖) :
    IsConnected {p : Circle × Circle | A p.1 + (p.2 : ℂ) * B p.1 = 0} := by
  let S := {p : Circle × Circle | A p.1 + (p.2 : ℂ) * B p.1 = 0}
  let f : S → Circle := fun p ↦ p.val.1
  have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hclosed.isCompact
  have hfiber : ∀ x : Circle, IsConnected (f ⁻¹' {x}) := by
    intro x
    by_cases h : B x = 0
    · have h' : A x = 0 := norm_eq_zero.mp (by rw [hnorm, h, norm_zero])
      let j : Circle → S := fun s ↦ ⟨(x,s), by simp [S,h,h']⟩
      have hset : f ⁻¹' {x} = Set.range j := by
        ext p
        constructor
        · intro hp
          exact ⟨p.val.2, Subtype.ext (Prod.ext (show p.val.1 = x from hp).symm rfl)⟩
        · rintro ⟨s,rfl⟩
          rfl
      rw [hset]
      exact isConnected_range (by unfold j; fun_prop)
    · let s : Circle := ⟨-A x / B x, by
        change -A x / B x ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_div, norm_neg, hnorm,
          div_self (norm_ne_zero_iff.mpr h)]⟩
      have hs : A x + (s : ℂ) * B x = 0 := by
        change A x + (-A x / B x) * B x = 0
        rw [div_mul_cancel₀ _ h, add_neg_cancel]
      let q : S := ⟨(x,s), hs⟩
      have hset : f ⁻¹' {x} = {q} := by
        ext p
        constructor
        · intro hp
          have hx : p.val.1 = x := hp
          have hp' : A p.val.1 + (p.val.2 : ℂ) * B p.val.1 = 0 := p.property
          rw [hx] at hp'
          exact Subtype.ext (Prod.ext hx
            (Circle.ext (mul_right_cancel₀ h (add_left_cancel (hp'.trans hs.symm)))))
        · rintro (rfl : p = q)
          rfl
      rw [hset]
      exact isConnected_singleton
  have hsur : Function.Surjective f := fun x ↦ (hfiber x).nonempty
  have hq := Topology.IsQuotientMap.of_surjective_continuous hsur
    (show Continuous f by unfold f; fun_prop)
  have h := hq.isCoinducing.isConnected_preimage_of_isClosed hfiber isClosed_univ isConnected_univ
  rw [Set.preimage_univ] at h
  exact isConnected_iff_connectedSpace.mpr (connectedSpace_iff_univ.mpr h)

end CutContact
