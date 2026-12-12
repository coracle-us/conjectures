import JointFraction

/-!
# Exact interior representatives in one family

Every false ideal is separated on its own tuple by the sparse observable.
Every true ideal gains a strictly positive identity term. This is uniform
over the full set of labels and compatible with the same channels.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {q : ℕ} [NeZero q]
  {U : Set (Ideal α)}

def state (c : Assignment d q) (U : Set (Ideal α)) : Op d :=
  dilute (source c U) (fraction α q)

theorem channel_state (he : FullSlots d q) (c : Assignment d q) (U V : Set (Ideal α)) :
    channel c V (state c U) = state c (U ∪ V) := channel_dilute he c U V _

variable [Nonempty α]

theorem witness_dilute (c : Assignment d q) {H : Index α} (hu : H.val ∉ U)
    (f : Fits H.val q) (p : ℝ) :
    (W f * readBlock (slot d q (c H)) (dilute (source c U) p)).trace =
      (((q:ℝ) * (p / (ambient d:ℝ) * gap H.val q -
        (1-p) * (count α:ℝ)⁻¹ * (N H.val q:ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [read_false c hu, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, trace_add,
    trace_smul, trace_smul, W_X H.property, W_trace, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem witness_negative (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (c : Assignment d q) {H : Index α} (hu : H.val ∉ U) :
    (W (all_fit hq H.val) * readBlock (slot d q (c H)) (state c U)).trace < 0 := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [state, witness_dilute c hu]
  exact Complex.neg_iff.mpr
    ⟨mul_neg_of_pos_of_neg hp (sub_neg.mpr (fraction_separates hd hn hq H)), rfl⟩

theorem no_false (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (c : Assignment d q) (hu : IsLabel U) :
    profile (pure d) (state c U) ⊆ U := by
  intro L hl
  by_contra hno
  let H : Index α := ⟨L, false_proper hu hno⟩
  have hn' := witness_negative hd hn hq c (U := U) (H := H) hno
  exact hn'.not_ge (W_nonneg H.property _ (read_mixed _ (profile_mixed hl)))

theorem state_inside (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (c : Assignment d q) (hu : IsLabel U) :
    Inside d U (state c U) := by
  obtain ⟨hp, hlt⟩ := fraction_bounds α (hn.trans hq)
  exact dilute_inside hd (source_density hn hq c hu) hp hlt.le hu.1
    (source_profile hn hq c hu).ge (no_false hd hn hq c hu)

theorem state_profile (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (c : Assignment d q) (hu : IsLabel U) :
    profile (pure d) (state c U) = U := (state_inside hd hn hq c hu).center.2

end
end PartitionClasses.Labels.Joint
