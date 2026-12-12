import AllIdeals

/-!
# Joint channels act by unions

Each proper ideal is assigned to a distinct tuple. A channel labeled
by V resets exactly the tuples assigned to ideals in V. Unused tuples
remain unchanged after the first measurement.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Finset Matrix

variable {α : Type} {d : α → ℕ} {q : ℕ}

def selected (c : Assignment d q) (V : Set (Ideal α)) : Set (Flag d q) :=
  {l | ∃ H : Index α, c H = l ∧ H.val ∈ V}

theorem selected_iff (c : Assignment d q) (V : Set (Ideal α)) (H : Index α) :
    c H ∈ selected c V ↔ H.val ∈ V := by
  constructor
  · rintro ⟨J, hj, hv⟩
    exact c.injective hj ▸ hv
  · exact fun h => ⟨H, rfl, h⟩

theorem selected_union (c : Assignment d q) (V W : Set (Ideal α)) :
    selected c (V ∪ W) = selected c V ∪ selected c W := by
  ext l
  constructor
  · rintro ⟨H, he, (hv | hw)⟩
    · exact Or.inl ⟨H, he, hv⟩
    · exact Or.inr ⟨H, he, hw⟩
  · rintro (⟨H, he, hv⟩ | ⟨H, he, hw⟩)
    · exact ⟨H, he, Or.inl hv⟩
    · exact ⟨H, he, Or.inr hw⟩

variable [Fintype α] [DecidableEq α]

def channel (c : Assignment d q) (V : Set (Ideal α)) : Channel d :=
  conditional (selected c V)

def data (U : Set (Ideal α)) (H : Index α) (q : ℕ) : Space α q := by
  classical
  exact if H.val ∈ U then white α q else rho H.val q

variable [NeZero q]

theorem channel_locc (he : FullSlots d q) (c : Assignment d q) (V : Set (Ideal α)) :
    FiniteLOCC d (channel c V) :=
  conditional_locc he _

theorem channel_unital (he : FullSlots d q) (c : Assignment d q) (V : Set (Ideal α)) :
    channel c V 1 = 1 := conditional_unital he _

theorem channel_comp (c : Assignment d q) (V W : Set (Ideal α)) :
    (channel c V).comp (channel c W) = channel c (V ∪ W) := by
  rw [channel, channel, channel, conditional_comp, selected_union]

theorem data_trace (U : Set (Ideal α)) (H : Index α) : (data U H q).trace = 1 := by
  unfold data
  split
  · exact white_trace (data_size_pos α)
  · exact rho_trace H.property

theorem data_choice (U V : Set (Ideal α)) (H : Index α) :
    choice α q (H.val ∈ V) (data U H q) = data (U ∪ V) H q := by
  by_cases h : H.val ∈ V
  · rw [choice, if_pos h, depolarize_apply, data_trace, one_smul,
      data, if_pos (show H.val ∈ U ∪ V from Or.inr h)]
  · rw [choice, if_neg h, LinearMap.id_apply]
    by_cases hu : H.val ∈ U
    · rw [data, if_pos hu, data, if_pos (show H.val ∈ U ∪ V from Or.inl hu)]
    · have hno : H.val ∉ U ∪ V := fun hm => hm.elim hu h
      rw [data, if_neg hu, data, if_neg hno]

theorem channel_data (c : Assignment d q) (U V : Set (Ideal α)) (H : Index α) :
    channel c V (place (slot d q (c H)) (data U H q)) =
      place (slot d q (c H)) (data (U ∪ V) H q) := by
  rw [channel, conditional_place, selected_iff, data_choice]

theorem channel_unused (c : Assignment d q) (V : Set (Ideal α)) {l : Flag d q}
    (hl : l ∉ Set.range c) (B : Space α q) :
    channel c V (place (slot d q l) B) = place (slot d q l) B := by
  have hs : l ∉ selected c V := by
    rintro ⟨H, he, _⟩
    exact hl ⟨H, he⟩
  rw [channel, conditional_place, choice, if_neg hs, LinearMap.id_apply]

end
end PartitionClasses.Labels.Joint
