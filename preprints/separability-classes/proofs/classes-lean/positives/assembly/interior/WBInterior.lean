import TraceCorrection

/-!
# Every nonempty class contains a rational open ball

The center has entries in ℚ(i). Every trace-one Hermitian matrix
in the specified ball is positive definite and has exactly the same
physical profile. Distances use the entrywise maximum norm.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : α → ℕ}
  {U : Set (Ideal α)}

theorem interior_theorem (hd : ∀ i, 0 < d i)
    (h : ∃ B : Op d, Density B ∧ profile (pure d) B = U) :
    ∃ A : Op d, (∀ i j, ∃ a b : ℚ, (A i j).re = (a:ℝ) ∧ (A i j).im = (b:ℝ)) ∧
      Density A ∧ A.PosDef ∧ profile (pure d) A = U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ B : Op d, B.IsHermitian → B.trace = 1 →
        ‖B - A‖ < ε → B.PosDef ∧ profile (pure d) B = U := by
  obtain ⟨A, ha, hi⟩ := rational_inside hd h
  exact ⟨A, ha, hi.density, hi.center.1, hi.center.2, hi.ball⟩

theorem dimension_and_interior (hd : ∀ i, 0 < d i) (hu : IsLabel U)
    (hc : countFalse U = 0 ∨ countFalse U ≤ ∏ i, d i / palette U) :
    ∃ A : Op d, RationalMatrix A ∧ Density A ∧ A.PosDef ∧
      profile (pure d) A = U ∧ Inside d U A := by
  have h : Realizes d U := by
    rcases Nat.eq_zero_or_pos (countFalse U) with hr | hr
    · exact (assembly_theorem hu).1 hr d hd
    · exact realize_palette hu hr (hc.resolve_left hr.ne')
  obtain ⟨A, ha, hi⟩ := rational_inside hd h
  exact ⟨A, ha, hi.density, hi.center.1, hi.center.2, hi⟩

end
end PartitionClasses.Labels

#print axioms PartitionClasses.Labels.Polar.entry_ball
#print axioms PartitionClasses.Labels.test_compact
#print axioms PartitionClasses.Labels.interior_theorem
#print axioms PartitionClasses.Labels.dimension_and_interior
