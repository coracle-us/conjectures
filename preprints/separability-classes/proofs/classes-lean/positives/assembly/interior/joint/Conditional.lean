import ResetData

/-!
# Two-round channels indexed by sets of flags

The first broadcast determines whether the local parties preserve or
reset their data. Even on general inputs the effect of a composition
is a single conditional reset on the union of the selected sets.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {q : ℕ}

def choice (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) (p : Prop) :
    Space α q →ₗ[ℂ] Space α q := by
  classical
  exact if p then depolarize α q else LinearMap.id

def decision (d : α → ℕ) (q : ℕ) (p : Prop) : Channel d := by
  classical
  exact if p then flush d q else LinearMap.id

def conditional (S : Set (Flag d q)) : Channel d :=
  stage (measure d q) (fun l => decision d q (l ∈ S))

variable [NeZero q]

theorem decision_locc (he : FullSlots d q) (p : Prop) : FiniteLOCC d (decision d q p) := by
  by_cases hp : p
  · rw [decision, if_pos hp]
    exact flush_locc he
  · rw [decision, if_neg hp]
    exact .skip

theorem conditional_locc (he : FullSlots d q) (S : Set (Flag d q)) :
    FiniteLOCC d (conditional S) :=
  .round _ (measure_complete he) _ (fun _ => decision_locc he _)

theorem conditional_apply (S : Set (Flag d q)) (A : Op d) :
    conditional S A = ∑ l : Flag d q, place (slot d q l)
      (choice α q (l ∈ S) (readBlock (slot d q l) A)) := by
  rw [conditional, stage_apply]
  apply sum_congr rfl
  intro l _
  rw [measured]
  by_cases h : l ∈ S
  · rw [decision, choice, if_pos h, if_pos h, flush_place]
  · rw [decision, choice, if_neg h, if_neg h, LinearMap.id_apply, LinearMap.id_apply]

theorem conditional_read (S : Set (Flag d q)) (l : Flag d q) (A : Op d) :
    readBlock (slot d q l) (conditional S A) =
      choice α q (l ∈ S) (readBlock (slot d q l) A) := by
  rw [conditional_apply]
  exact read_slot_sum l _

theorem conditional_place (S : Set (Flag d q)) (l : Flag d q) (B : Space α q) :
    conditional S (place (slot d q l) B) =
      place (slot d q l) (choice α q (l ∈ S) B) := by
  rw [conditional_apply, Fintype.sum_eq_single l]
  · rw [read_place]
  · intro m hm
    rw [read_other hm, map_zero, map_zero]

theorem conditional_unital (he : FullSlots d q) (S : Set (Flag d q)) :
    conditional S 1 = 1 := by
  rw [conditional_apply]
  refine Eq.trans ?_ (place_sum_one he)
  apply sum_congr rfl
  intro l _
  rw [read_one]
  by_cases h : l ∈ S
  · rw [choice, if_pos h, depolarize_one]
  · rw [choice, if_neg h, LinearMap.id_apply]

theorem choice_or (p r : Prop) (B : Space α q) :
    choice α q p (choice α q r B) = choice α q (p ∨ r) B := by
  by_cases hp : p <;> by_cases hr : r <;>
    simp [choice, hp, hr, depolarize_apply, white_trace (data_size_pos α (q := q))]

theorem conditional_comp (S T : Set (Flag d q)) :
    (conditional S).comp (conditional T) = conditional (S ∪ T) := by
  apply LinearMap.ext
  intro A
  rw [LinearMap.comp_apply, conditional_apply, conditional_apply (S ∪ T)]
  apply sum_congr rfl
  intro l _
  rw [conditional_read, choice_or]
  rfl

end
end PartitionClasses.Labels
