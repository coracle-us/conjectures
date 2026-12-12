import MaximalColors

/-!
# Counts for the boundary construction

A forbidden word can occur for at most one maximal partition. If
that partition needs all q colors, the word cannot occur in any of
its q terms with a deleted color. Every word uses at least one color
on a nonempty site set, giving a uniform bound on all other terms.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset

variable {α : Type} {q : ℕ} {H : Ideal α}

def missing (P : Setoid α) (w : Color α q) : ℝ :=
  ∑ a : Fin q, mark (valid P (univ.erase a) w)

theorem missing_pair {a b : Fin q} (h : a ≠ b) :
    (∑ j : Fin q, mark (a ≠ j ∧ b ≠ j)) = (q:ℝ)-2 := by
  have he : ∀ j : Fin q, mark (a ≠ j ∧ b ≠ j) =
      (1 : ℝ) - (if a = j then 1 else 0) - (if b = j then 1 else 0) := by
    intro j
    by_cases ha : a = j
    · subst j
      simp [mark, Ne.symm h]
    by_cases hb : b = j <;> simp [mark, ha, hb]
  simp only [he, sum_sub_distrib, Fintype.sum_ite_eq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem missing_le [Nonempty α] (P : Setoid α) (w : Color α q) :
    missing P w ≤ (q:ℝ)-1 := by
  obtain ⟨i⟩ := ‹Nonempty α›
  calc
    _ ≤ ∑ a : Fin q, ((1:ℝ) - if w i = a then 1 else 0) := by
      apply sum_le_sum
      intro a _
      by_cases ha : w i = a
      · rw [if_pos ha, mark_not (fun hv => (mem_erase.mp (hv.2 i)).1 ha)]
        norm_num
      · rw [if_neg ha, sub_zero]
        exact mark_le_one _
    _ = _ := by simp [sum_sub_distrib]

theorem valid_peak_eq {w : Color α q} {A : Finset (Fin q)} {σ : Peak H}
    (hw : Setoid.ker w ∈ H.val) (hv : valid σ.val A w) : σ.val = Setoid.ker w :=
  le_antisymm hv.1 (σ.property.2 hw hv.1)

theorem uses_every_color (w : Color α q) (he : blocks (Setoid.ker w) = q) :
    Function.Surjective w := by
  have hb : Function.Bijective (Setoid.kerLift w) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨Setoid.kerLift_injective _, ?_⟩
    simpa only [Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] using
      (show Nat.card (Quotient (Setoid.ker w)) = q from he)
  intro a
  obtain ⟨b, hb⟩ := hb.2 a
  obtain ⟨i, rfl⟩ := Quotient.mk_surjective b
  exact ⟨i, hb⟩

theorem forbidden_missing {σ : Peak H} (he : blocks σ.val = q)
    {w : Color α q} (hw : Setoid.ker w ∈ H.val) :
    missing σ.val w = 0 := by
  apply sum_eq_zero
  intro a _
  apply mark_not
  intro hv
  rw [valid_peak_eq hw hv] at he
  obtain ⟨i, hi⟩ := uses_every_color w he a
  exact (mem_erase.mp (hv.2 i)).1 hi

variable [Fintype α]

def total (H : Ideal α) (w : Color α q) : ℝ :=
  ∑ σ : Peak H, mark (valid σ.val univ w)

theorem total_le (H : Ideal α) (w : Color α q) : total H w ≤ (width H : ℝ) := by
  calc
    _ ≤ ∑ _σ : Peak H, (1:ℝ) := sum_le_sum fun _ _ => mark_le_one _
    _ = _ := by rw [sum_const, card_univ, peak_card, nsmul_eq_mul, mul_one]

theorem forbidden_total {w : Color α q} (hw : Setoid.ker w ∈ H.val) :
    total H w ≤ 1 := by
  by_cases he : ∃ σ : Peak H, valid σ.val univ w
  · obtain ⟨σ, hv⟩ := he
    rw [total, Fintype.sum_eq_single σ]
    · exact mark_le_one _
    · intro τ hne
      exact mark_not fun ht =>
        hne (Subtype.ext ((valid_peak_eq hw ht).trans (valid_peak_eq hw hv).symm))
  · rw [total, sum_eq_zero (fun σ _ => mark_not (fun h => he ⟨σ, h⟩))]
    exact zero_le_one

end
end PartitionClasses.Labels
