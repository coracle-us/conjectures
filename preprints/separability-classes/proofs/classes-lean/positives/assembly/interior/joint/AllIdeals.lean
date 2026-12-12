import Conditional

/-!
# A simultaneous assignment of flags to proper ideals

All proper ideals use a common palette. The smallest admissible equal
side count for the flag grid is the ceiling of its real nth root.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Finset

variable {α : Type} {d : α → ℕ} {q : ℕ}

abbrev Index (α : Type) := {H : Ideal α // Proper H}

abbrev Assignment (d : α → ℕ) (q : ℕ) := Index α ↪ Flag d q

def count (α : Type) := Nat.card (Index α)

theorem proper_iff (H : Ideal α) : Proper H ↔ H ≠ allPartitions α := by
  constructor
  · intro h he
    apply h
    rw [he]
    simp [allPartitions]
  · intro h ht
    apply h
    exact le_antisymm (le_allPartitions _) (show (allPartitions α).val ≤ H.val from
      LowerSet.coe_subset_coe.mp fun _ _ => H.val.lower le_top ht)

variable [Fintype α]

scoped instance indexFinite (α : Type) [Fintype α] : Fintype (Index α) := Fintype.ofFinite _

theorem index_card (α : Type) [Fintype α] : Fintype.card (Index α) = count α :=
  Nat.card_eq_fintype_card.symm

theorem count_eq (α : Type) [Fintype α] : count α = Nat.card (Ideal α) - 1 := by
  have he : {H : Ideal α | Proper H} = ({allPartitions α} : Set (Ideal α))ᶜ := by
    ext H
    simp [proper_iff]
  rw [count, show Nat.card (Index α) = _ from Nat.card_coe_set_eq {H : Ideal α | Proper H},
    he, Set.ncard_compl, Set.ncard_singleton]

theorem index_exists (hn : 2 ≤ Fintype.card α) : Nonempty (Index α) := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff_nontrivial.mp hn
  let s : LowerSet (Setoid α) := ⟨{P | P ≤ ⊥}, fun _ _ h ht => h.trans ht⟩
  let H : Ideal α := ⟨s, ⟨⊥, (show (⊥ : Setoid α) ≤ ⊥ from le_rfl)⟩⟩
  refine ⟨H, ?_⟩
  intro ht
  have hle : (⊤ : Setoid α) ≤ ⊥ := ht
  exact hij (hle (Setoid.eq_top_iff.mp rfl i j))

theorem count_pos (hn : 2 ≤ Fintype.card α) : 0 < count α := by
  rw [← index_card]
  exact Fintype.card_pos_iff.mpr (index_exists hn)

theorem all_fit (hq : Fintype.card α ≤ q) (H : Ideal α) : Fits H q :=
  fun σ => (blocks_le_sites σ.val).trans hq

def side (α : Type) [Fintype α] :=
  ⌈(count α:ℝ) ^ ((Fintype.card α:ℝ)⁻¹)⌉₊

theorem side_bound (hn : 2 ≤ Fintype.card α) : count α ≤ side α ^ Fintype.card α := by
  have hp : (0:ℝ) ≤ count α := by positivity
  have he := pow_le_pow_left₀ (Real.rpow_nonneg hp ((Fintype.card α:ℝ)⁻¹))
    (Nat.le_ceil _) (Fintype.card α)
  rw [Real.rpow_inv_natCast_pow hp (by omega)] at he
  exact_mod_cast he

theorem side_pos (hn : 2 ≤ Fintype.card α) : 0 < side α := by
  have hp := (count_pos hn).trans_le (side_bound hn)
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, zero_pow (by omega : Fintype.card α ≠ 0)] at hp
  exact lt_irrefl _ hp

theorem full_uniform (α : Type) {q m : ℕ} (hp : 0 < q) :
    FullSlots (uniform α (q*m)) q :=
  fun _ => by rw [uniform, Nat.mul_div_cancel_left _ hp, Nat.mul_comm]

variable [DecidableEq α]

theorem assignment_exists (h : count α ≤ ∏ i, d i / q) : Nonempty (Assignment d q) :=
  Function.Embedding.nonempty_of_card_le (by rw [flag_capacity, index_card]; exact h)

theorem balanced_assignment (hp : 0 < q) {m : ℕ} (h : count α ≤ m^Fintype.card α) :
    Nonempty (Assignment (uniform α (q*m)) q) := by
  apply assignment_exists
  simpa only [uniform, Nat.mul_div_cancel_left _ hp, prod_const, card_univ] using h

end
end PartitionClasses.Labels.Joint
