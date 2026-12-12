import JointChannels

/-!
# A joint family before the white admixture

The source for U gives every proper ideal the same total weight.
Its data is white precisely on the selected tuples. The same family
of channels works for every common ambient white admixture.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Finset Matrix

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {q : ℕ} [NeZero q]
  {U : Set (Ideal α)}

def source (c : Assignment d q) (U : Set (Ideal α)) : Op d :=
  (count α:ℝ)⁻¹ • assemble c (fun H => data U H q)

theorem source_read (c : Assignment d q) (U : Set (Ideal α)) (H : Index α) :
    readBlock (slot d q (c H)) (source c U) = (count α:ℝ)⁻¹ • data U H q := by
  rw [source, LinearMap.map_smul_of_tower, read_assemble]

theorem source_trace (hn : 2 ≤ Fintype.card α) (c : Assignment d q) (U : Set (Ideal α)) :
    (source c U).trace = 1 := by
  have hp : (count α:ℂ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  rw [source, trace_smul, assemble_trace]
  simp only [data_trace, sum_const, card_univ, index_card, nsmul_eq_mul, mul_one,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hp]

theorem channel_source (c : Assignment d q) (U V : Set (Ideal α)) :
    channel c V (source c U) = source c (U ∪ V) := by
  rw [source, source, LinearMap.map_smul_of_tower, assemble, assemble, map_sum]
  exact congrArg _ (sum_congr rfl fun H _ => channel_data c U V H)

theorem channel_dilute (he : FullSlots d q) (c : Assignment d q) (U V : Set (Ideal α))
    (p : ℝ) : channel c V (dilute (source c U) p) = dilute (source c (U ∪ V)) p := by
  rw [dilute, dilute, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    channel_source, channel_unital he]

theorem read_false (c : Assignment d q) {H : Index α} (h : H.val ∉ U) (p : ℝ) :
    readBlock (slot d q (c H)) (dilute (source c U) p) =
      ((1-p) * (count α:ℝ)⁻¹ * (N H.val q:ℝ)⁻¹) • X H.val q +
      (p / (ambient d:ℝ)) • (1 : Space α q) := by
  rw [dilute, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    source_read, read_one, data, if_neg h, rho, smul_smul, smul_smul]

variable [Nonempty α]

theorem data_iff (hq : Fintype.card α ≤ q) (U : Set (Ideal α)) (H : Index α)
    (L : Ideal α) : data U H q ∈ mixed (uniform α q) L ↔ H.val ∈ U ∨ ¬ L ≤ H.val := by
  by_cases h : H.val ∈ U
  · rw [data, if_pos h]
    exact iff_of_true (PointedCone.smul_mem _ (inv_nonneg.mpr (data_size_pos _).le)
      (I_mixed L q)) (Or.inl h)
  · rw [data, if_neg h, or_iff_right h, ← profile_iff_mixed (rho_trace H.property)]
    exact rho_profile H.property (all_fit hq H.val) L

theorem source_profile (hn : 2 ≤ Fintype.card α) (hq : Fintype.card α ≤ q)
    (c : Assignment d q) (hu : IsLabel U) : profile (pure d) (source c U) = U := by
  have hp : 0 < (count α:ℝ) := by exact_mod_cast count_pos hn
  ext L
  rw [profile_iff_mixed (source_trace hn c U), source,
    PointedCone.smul_mem_iff _ (inv_pos.mpr hp), assemble_mixed]
  constructor
  · intro h
    by_contra hl
    let H : Index α := ⟨L, false_proper hu hl⟩
    exact ((data_iff hq U H L).mp (h H)).elim hl (fun hne => hne le_rfl)
  · intro hl H
    exact (data_iff hq U H L).mpr (or_iff_not_imp_left.mpr fun hf hle => hf (hu.2 hle hl))

theorem source_density (hn : 2 ≤ Fintype.card α) (hq : Fintype.card α ≤ q)
    (c : Assignment d q) (hu : IsLabel U) : Density (source c U) := by
  obtain ⟨L, hl⟩ := hu.1
  exact density_of_test (show L ∈ profile (pure d) (source c U) by rwa [source_profile hn hq c hu])

end
end PartitionClasses.Labels.Joint
