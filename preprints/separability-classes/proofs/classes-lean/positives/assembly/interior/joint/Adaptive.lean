import ProductOperators

/-!
# Finite-round local operations and classical communication

A round consists of one complete local instrument per site. The
outcome tuple is broadcast and selects the next protocol. Choices
of instruments at later rounds may depend on all earlier outcomes.
Every such protocol has a product Kraus representation and preserves
trace. The identity protocol performs no measurements.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}

def stage {κ : α → Type} [∀ i, Fintype (κ i)] (F : Instrument d κ)
    (next : (∀ i, κ i) → Channel d) : Channel d :=
  ∑ a, (next a).comp (sandwich (branch F a))

theorem stage_apply {κ : α → Type} [∀ i, Fintype (κ i)] (F : Instrument d κ)
    (next : (∀ i, κ i) → Channel d) (A : Op d) :
    stage F next A = ∑ a, next a (sandwich (branch F a) A) := by
  simp only [stage, LinearMap.sum_apply, LinearMap.comp_apply]

inductive FiniteLOCC (d : α → ℕ) : Channel d → Prop where
  | skip : FiniteLOCC d LinearMap.id
  | round {κ : α → Type} [∀ i, Fintype (κ i)] (F : Instrument d κ)
      (h : Complete F) (next : (∀ i, κ i) → Channel d)
      (hn : ∀ a, FiniteLOCC d (next a)) : FiniteLOCC d (stage F next)

variable {φ : Channel d}

theorem FiniteLOCC.trace_preserving (h : FiniteLOCC d φ) : TracePreserving φ := by
  induction h with
  | skip => exact fun _ => rfl
  | round F hc next _ ih =>
    intro A
    rw [stage_apply, trace_sum]
    exact (sum_congr rfl fun a _ => ih a _).trans (complete_trace hc A)

theorem sandwich_mul (K L A : Op d) :
    sandwich K (sandwich L A) = sandwich (K * L) A := by
  simp only [sandwich_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem FiniteLOCC.product (h : FiniteLOCC d φ) : ProductKraus φ := by
  induction h with
  | skip =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, ?_⟩
    intro A
    simp [tensor_one, sandwich_apply]
  | @round κ inst F _ next _ ih =>
    unfold ProductKraus at ih
    choose β hs G hg using ih
    let _ : ∀ a, Fintype (β a) := hs
    let V : (Σ a, β a) → Factors d := fun p i => G p.1 p.2 i * F i (p.1 i)
    refine ⟨_, inferInstance, V, fun A => ?_⟩
    rw [stage_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [hg]
    apply sum_congr rfl
    intro b _
    rw [sandwich_mul, branch, tensor_mul]

theorem FiniteLOCC.mixed (h : FiniteLOCC d φ) {L : Ideal α} {A : Op d}
    (ha : A ∈ Labels.mixed d L) : φ A ∈ Labels.mixed d L := h.product.mixed ha

theorem FiniteLOCC.profile_le [Nonempty α] (h : FiniteLOCC d φ) {A : Op d} (ha : Density A) :
    profile (pure d) A ⊆ profile (pure d) (φ A) :=
  h.product.profile_le ((h.trace_preserving A).trans ha.2)

end
end PartitionClasses.Labels
