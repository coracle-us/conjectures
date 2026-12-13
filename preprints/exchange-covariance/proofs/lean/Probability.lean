import Hellinger

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


variable {α : Type*} [DecidableEq α] [Fintype α] (M : Matroid α) (w : α → ℝ)

open scoped Classical in
def eventMass (P : Finset α → Prop) : ℝ :=
  ∑ B ∈ univ.filter (fun U : Finset α => M.IsBase (↑U : Set α) ∧ P U), ∏ j ∈ B, w j

def total := eventMass M w (fun _ => True)
def prob (P : Finset α → Prop) := eventMass M w P / total M w

/-- This event on full bases has probability zero when the direction is unavailable. -/
def move (e f : α) (B : Finset α) : Prop :=
  e ∈ B ∧ f ∉ B ∧ M.IsBase (↑(insert f (B.erase e)) : Set α)

lemma partition (P A : Finset α → Prop) :
    eventMass M w P = eventMass M w (fun B => P B ∧ A B)
      + eventMass M w (fun B => P B ∧ ¬ A B) := by
  classical
  let F := univ.filter (fun U : Finset α => M.IsBase (↑U : Set α) ∧ P U)
  have ha := sum_filter_add_sum_filter_not F A (fun B => ∏ j ∈ B, w j)
  simpa only [eventMass,F,filter_filter,and_assoc] using ha.symm

variable (e f : α)
lemma move_mass : eventMass M w (move M e f) = swapMass M e f w := by
  classical
  unfold eventMass swapMass
  apply sum_congr _ fun _ _ => rfl
  ext B
  simp [mem_swappable,move]

lemma any_move : eventMass M w (fun B => move M e f B ∨ move M f e B) =
    swapMass M e f w + swapMass M f e w := by
  rw [partition _ _ _ (move M e f),← move_mass,← move_mass]
  congr 2
  · ext B
    tauto
  · ext B
    unfold move
    tauto

lemma joint_mass : eventMass M w (fun B => e ∈ B ∧ f ∈ B) = mass M w e f true true := by
  classical
  simp [eventMass,mass,slice]

lemma marg_mass : eventMass M w (fun B => e ∈ B) =
    mass M w e f true true + mass M w e f true false := by
  classical
  rw [partition _ _ _ (fun B => f ∈ B),joint_mass]
  simp [eventMass,mass,slice]

lemma other_marg : eventMass M w (fun B => f ∈ B) =
    mass M w e f true true + mass M w e f false true := by
  classical
  rw [partition _ _ _ (fun B => e ∈ B)]
  simp only [eventMass,mass,slice,iff_true,Bool.false_eq_true,iff_false]
  congr 3 <;> (ext B; simp; tauto)

lemma total_split : total M w = mass M w e f false false + mass M w e f true false +
    mass M w e f false true + mass M w e f true true := by
  classical
  unfold total
  rw [partition _ _ _ (fun B => e ∈ B)]
  simp only [true_and]
  rw [marg_mass M w e f, partition _ _ (fun B => e ∉ B) (fun B => f ∈ B)]
  simp only [eventMass,mass,slice,iff_true,Bool.false_eq_true,iff_false]
  ring

lemma total_pos (hw : ∀ i, 0 < w i) : 0 < total M w := by
  classical
  obtain ⟨U,hu⟩ := M.exists_isBase
  unfold total eventMass
  refine sum_pos (fun _ _ => prod_pos fun i _ => hw i) ⟨U.toFinset,?_⟩
  simp [hu]

end Corr
