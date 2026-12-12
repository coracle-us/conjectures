import JointRational

/-!
# Conversion of the common representatives

Inclusion of labels is necessary even for limits of trace-preserving
maps with product Kraus representations. It is sufficient by one of
the constructed two-round protocols.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : α → ℕ}
  {q : ℕ} [NeZero q] {U V : Set (Ideal α)}

theorem state_obstruction (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (c : Assignment d q) (hu : IsLabel U) (hv : IsLabel V)
    (h : state c V ∈ closure (productOutputs (state c U))) : U ⊆ V := by
  have hm := closed_product_obstruction (state_inside hd hn hq c hu).density h
  rwa [state_profile hd hn hq c hu, state_profile hd hn hq c hv] at hm

omit [Nonempty α] in
theorem converts (he : FullSlots d q) (c : Assignment d q) (h : U ⊆ V) :
    channel c V (state c U) = state c V := by
  rw [channel_state he, Set.union_eq_right.mpr h]

theorem convert_iff (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (he : FullSlots d q) (c : Assignment d q)
    (hu : IsLabel U) (hv : IsLabel V) :
    (∃ φ : Channel d, FiniteLOCC d φ ∧ φ (state c U) = state c V) ↔ U ⊆ V := by
  constructor
  · rintro ⟨φ, hp, ha⟩
    exact state_obstruction hd hn hq c hu hv
      (subset_closure ⟨φ, hp.product, hp.trace_preserving, ha⟩)
  · exact fun h => ⟨channel c V, channel_locc he c V, converts he c h⟩

theorem closure_convert_iff (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (he : FullSlots d q) (c : Assignment d q)
    (hu : IsLabel U) (hv : IsLabel V) :
    state c V ∈ closure (productOutputs (state c U)) ↔ U ⊆ V := by
  refine ⟨state_obstruction hd hn hq c hu hv, fun h => ?_⟩
  have hc := channel_locc he c V
  exact subset_closure ⟨_, hc.product, hc.trace_preserving, converts he c h⟩

abbrev States (d : α → ℕ) := Set (Ideal α) → Op d
abbrev Channels (d : α → ℕ) := Set (Ideal α) → Channel d

/-- A family of exact real rational representatives and finite protocols.
The channel identities are equalities of linear maps. -/
structure Family (d : α → ℕ) (A : States d) (Φ : Channels d) : Prop where
  real : ∀ U, RealEntries (A U)
  density : ∀ U, IsLabel U → Density (A U)
  strict : ∀ U, IsLabel U → (A U).PosDef
  exactProfile : ∀ U, IsLabel U → profile (pure d) (A U) = U
  inside : ∀ U, IsLabel U → Inside d U (A U)
  protocol : ∀ V, FiniteLOCC d (Φ V)
  positive : ∀ V, CompletelyPositive (Φ V)
  deterministic : ∀ V, TracePreserving (Φ V)
  unital : ∀ V, Φ V 1 = 1
  action : ∀ U V, Φ V (A U) = A (U ∪ V)
  compose : ∀ V W, (Φ V).comp (Φ W) = Φ (V ∪ W)
  conversion : ∀ U V, IsLabel U → IsLabel V →
    ((∃ φ : Channel d, FiniteLOCC d φ ∧ φ (A U) = A V) ↔ U ⊆ V)
  limits : ∀ U V, IsLabel U → IsLabel V →
    (A V ∈ closure (productOutputs (A U)) ↔ U ⊆ V)

theorem family (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (he : FullSlots d q) (c : Assignment d q) :
    Family d (state c) (channel c) where
  real := state_real c
  density _ hu := (state_inside hd hn hq c hu).density
  strict _ hu := (state_inside hd hn hq c hu).center.1
  exactProfile _ hu := state_profile hd hn hq c hu
  inside _ hu := state_inside hd hn hq c hu
  protocol := channel_locc he c
  positive V := (channel_locc he c V).completely_positive
  deterministic V := (channel_locc he c V).trace_preserving
  unital := channel_unital he c
  action := channel_state he c
  compose := channel_comp c
  conversion _ _ := convert_iff hd hn hq he c
  limits _ _ := closure_convert_iff hd hn hq he c

end
end PartitionClasses.Labels.Joint
