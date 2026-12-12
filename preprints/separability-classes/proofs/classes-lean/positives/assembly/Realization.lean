import FalseIdeals
import Physical

/-!
# Realizing an arbitrary label

For every maximal false ideal choose a distinct flag and insert its
atom. After summation, one positive scalar normalizes the operator.
The assembled trace is the sum of the original atom traces.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {q : ℕ}
  {U : Set (Ideal α)}

def Realizes (d : α → ℕ) (U : Set (Ideal α)) := ∃ B : Op d, Density B ∧ profile (pure d) B = U

theorem true_all (d : α → ℕ) (hd : ∀ i, 0 < d i) : Realizes d Set.univ := by
  let w : Word d := fun i => ⟨0, hd i⟩
  let x := (Pi.single w 1 : Word d → ℂ)
  have ht : (projector x).trace = 1 := by
    simp only [trace, diag_apply, projector_entry]
    rw [Fintype.sum_eq_single w]
    · simp [x]
    · intro v hv
      simp [x, hv]
  refine ⟨projector x, ⟨projector_positive _, ht⟩, Set.eq_univ_of_forall ?_⟩
  intro L
  obtain ⟨P, hp⟩ := L.property
  exact subset_convexHull ℝ _ ⟨P, hp, x, basis_product P w, ht, rfl⟩

theorem assign_slots (h : countFalse U ≤ ∏ i, d i / q) :
    Nonempty (Bad U ↪ Flag d q) :=
  Function.Embedding.nonempty_of_card_le (by rw [bad_card, flag_capacity]; exact h)

variable [NeZero q]

def combine (c : Bad U ↪ Flag d q) : Op d := assemble c (fun H => X H.val q)

def mass (U : Set (Ideal α)) (q : ℕ) : ℝ := ∑ H : Bad U, (N H.val q : ℝ)

theorem combine_trace (hu : IsLabel U) (c : Bad U ↪ Flag d q) :
    (combine c).trace = (mass U q : ℂ) := by
  rw [combine, assemble_trace, mass, Complex.ofReal_sum]
  exact sum_congr rfl fun H _ => (X_trace (false_proper hu H.property.1) q).trans
    (Complex.ofReal_natCast _).symm

omit [DecidableEq α] in
theorem mass_pos (hu : IsLabel U) (hr : 0 < countFalse U) : 0 < mass U q := by
  apply sum_pos _ (univ_nonempty_iff.mpr (bad_exists hr))
  intro H _
  exact_mod_cast N_positive (q := q) (false_proper hu H.property.1)

variable [Nonempty α]

theorem combine_iff (hu : IsLabel U) (c : Bad U ↪ Flag d q)
    (hf : ∀ H : Bad U, Fits H.val q) (L : Ideal α) :
    combine c ∈ mixed d L ↔ L ∈ U := by
  rw [combine, assemble_mixed, label_iff hu]
  exact forall_congr' fun H => X_profile (false_proper hu H.property.1) (hf H) L

theorem combined_state (hu : IsLabel U) (hr : 0 < countFalse U)
    (c : Bad U ↪ Flag d q) (hf : ∀ H : Bad U, Fits H.val q) :
    Density ((mass U q)⁻¹ • combine c) ∧
      profile (pure d) ((mass U q)⁻¹ • combine c) = U := by
  have he : profile (pure d) ((mass U q)⁻¹ • combine c) = U := by
    ext L
    exact (normalized_profile (mass_pos hu hr) (combine_trace hu c)).trans (combine_iff hu c hf L)
  obtain ⟨L, hl⟩ := hu.1
  exact ⟨density_of_test (show L ∈ profile (pure d) _ from he.symm ▸ hl), he⟩

theorem realize_fitting (hu : IsLabel U) (hr : 0 < countFalse U)
    (hf : ∀ H : Bad U, Fits H.val q) (hc : countFalse U ≤ ∏ i, d i / q) :
    Realizes d U := by
  obtain ⟨c⟩ := assign_slots hc
  exact ⟨_, combined_state hu hr c hf⟩

omit [NeZero q] in
theorem realize_palette (hu : IsLabel U) (hr : 0 < countFalse U)
    (hc : countFalse U ≤ ∏ i, d i / palette U) : Realizes d U := by
  have hq := (palette_bounds hu hr).1
  let : NeZero (palette U) := ⟨by omega⟩
  exact realize_fitting hu hr palette_fits hc

end
end PartitionClasses.Labels
