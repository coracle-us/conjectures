import LocalLinear

/-!
# The conversion obstruction for product Kraus maps

The argument applies to every finite sum of product Kraus branches,
independently of the protocol producing them. For trace-one outputs
it also passes to limits by closedness of the physical tests.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset Function

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}

def maskSites (F : Factors d) (s : Finset α) : Factors d :=
  fun i => if i ∈ s then F i else 1

theorem mask_insert (F : Factors d) {s : Finset α} {i : α} (hi : i ∉ s) :
    tensor (maskSites F (insert i s)) =
      tensor (atSite d i (F i)) * tensor (maskSites F s) := by
  rw [tensor_mul]
  apply congrArg (tensor (d := d))
  funext j
  by_cases hj : j = i
  · subst j
    simp [maskSites, atSite, hi]
  · simp [maskSites, atSite, hj]

theorem tensor_product (F : Factors d) {P : Setoid α} {x : Word d → ℂ} (hx : BlockProduct P x) :
    BlockProduct P (tensor F *ᵥ x) := by
  suffices h : ∀ s, BlockProduct P (tensor (maskSites F s) *ᵥ x) by
    have he : maskSites F univ = F := by funext i; simp [maskSites]
    simpa only [he] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : maskSites F ∅ = fun _ => 1 := by funext i; simp [maskSites]
    rw [he, tensor_one, one_mulVec]
    exact hx
  | @insert i s hi ih =>
    rw [mask_insert _ hi, ← mulVec_mulVec]
    exact atSite_product ih i (F i)

theorem tensor_mixed (F : Factors d) {B : Op d} {L : Ideal α} (hb : B ∈ mixed d L) :
    sandwich (tensor F) B ∈ mixed d L :=
  product_map _ (fun _ _ hx => ⟨_, tensor_product F hx, sandwich_pure _ _⟩) hb

def ProductKraus (φ : Channel d) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (F : β → Factors d), ∀ B,
    φ B = ∑ j, sandwich (tensor (F j)) B

theorem ProductKraus.mixed {φ : Channel d} (h : ProductKraus φ) {B : Op d} {L : Ideal α}
    (hb : B ∈ Labels.mixed d L) : φ B ∈ Labels.mixed d L := by
  obtain ⟨β, inst, F, he⟩ := h
  rw [he]
  exact Submodule.sum_mem _ fun j _ => tensor_mixed (F j) hb

def TracePreserving (φ : Channel d) := ∀ B : Op d, (φ B).trace = B.trace

variable [Nonempty α]

theorem ProductKraus.profile_le {φ : Channel d} (h : ProductKraus φ) {B : Op d}
    (ht : (φ B).trace = 1) :
    profile (pure d) B ⊆ profile (pure d) (φ B) :=
  fun _ hl => (profile_iff_mixed ht).mpr (h.mixed (profile_mixed hl))

def productOutputs (B : Op d) : Set (Op d) :=
  {A | ∃ φ : Channel d, ProductKraus φ ∧ TracePreserving φ ∧ φ B = A}

theorem closed_product_obstruction {A B : Op d} (hb : Density B)
    (ha : A ∈ closure (productOutputs B)) : profile (pure d) B ⊆ profile (pure d) A := by
  intro L hl
  suffices hs : productOutputs B ⊆ {C : Op d | L ∈ profile (pure d) C} from
    closure_minimal hs (test_compact d L).isClosed ha
  rintro C ⟨φ, hp, ht, rfl⟩
  exact hp.profile_le ((ht B).trans hb.2) hl

end
end PartitionClasses.Labels
