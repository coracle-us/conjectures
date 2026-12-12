import Realization

/-!
# The dimension-dependent existence theorem

The palette, the maximal false ideals, and the capacity bound are
computed from the given label and local dimensions. No classical flags,
states or witnesses are supplied as additional hypotheses.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : Set (Ideal α)}

theorem assembly_theorem (hu : IsLabel U) :
    (countFalse U = 0 → ∀ d : α → ℕ, (∀ i, 0 < d i) → Realizes d U) ∧
    (0 < countFalse U →
      2 ≤ palette U ∧ palette U ≤ Fintype.card α ∧
      (∃ H : Bad U, Tight H.val (palette U)) ∧
      ∀ d : α → ℕ, countFalse U ≤ (∏ i, d i / palette U) →
        ∃ B : Op d, Density B ∧ profile (pure d) B = U) := by
  constructor
  · intro hr d hd
    rw [count_zero_iff.mp hr]
    exact true_all d hd
  · intro hr
    exact ⟨(palette_bounds hu hr).1, (palette_bounds hu hr).2, palette_attained hr,
      fun _ => realize_palette hu hr⟩

theorem balanced (hu : IsLabel U) (hr : 0 < countFalse U)
    {m : ℕ} (hm : countFalse U ≤ m ^ Fintype.card α) :
    Realizes (uniform α (palette U * m)) U := by
  have hq := (palette_bounds hu hr).1
  have hp : 0 < palette U := by omega
  apply realize_palette hu hr
  simpa only [uniform, Nat.mul_div_cancel_left _ hp, prod_const, card_univ] using hm

theorem finite_realization (hu : IsLabel U) :
    ∃ k : ℕ, 2 ≤ k ∧ Realizes (uniform α k) U := by
  rcases Nat.eq_zero_or_pos (countFalse U) with hr | hr
  · exact ⟨2, le_rfl, (assembly_theorem hu).1 hr _ (fun _ => (show 0 < (2:ℕ) by decide))⟩
  · refine ⟨palette U * countFalse U, ?_, balanced hu hr (Nat.le_pow Fintype.card_pos)⟩
    exact (palette_bounds hu hr).1.trans (Nat.le_mul_of_pos_right _ hr)

end
end PartitionClasses.Labels

#print axioms PartitionClasses.Labels.assembly_theorem
#print axioms PartitionClasses.Labels.finite_realization
