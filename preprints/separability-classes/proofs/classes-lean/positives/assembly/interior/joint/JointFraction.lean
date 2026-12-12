import JointStates

/-!
# A common rational white fraction

The same positive fraction works for every label. The estimate only
uses three bounds. The number of words is at most qⁿ, the number of
maximal partitions is at most the total partition count, and the
ambient dimension is at least one.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Finset

variable {α : Type} {d : α → ℕ} {q : ℕ}

def upperGap (α : Type) (q : ℕ) : ℝ := (q:ℝ) - 2 + Nat.card (Setoid α)

variable [Fintype α]

def cost (α : Type) [Fintype α] (q : ℕ) : ℝ :=
  (count α:ℝ) * size α q * upperGap α q

def fraction (α : Type) [Fintype α] (q : ℕ) : ℝ := 1 / (2 * (1 + cost α q))

theorem gap_le (H : Ideal α) (q : ℕ) : gap H q ≤ upperGap α q := by
  have hw : width H ≤ Nat.card (Setoid α) := Set.ncard_le_card _
  exact add_le_add le_rfl (by exact_mod_cast hw)

theorem N_le (H : Ideal α) (q : ℕ) : (N H q:ℝ) ≤ size α q := by
  classical
  have he : N H q ≤ Nat.card (Color α q) := Set.ncard_le_card _
  rw [Nat.card_eq_fintype_card] at he
  simp only [Color, Fintype.card_fun, Fintype.card_fin] at he
  unfold size
  exact_mod_cast he

theorem cost_nonneg (α : Type) [Fintype α] (hq : 2 ≤ q) : 0 ≤ cost α q := by
  have he : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hg : 0 ≤ upperGap α q := add_nonneg (sub_nonneg.mpr he) (by positivity)
  unfold cost size
  positivity

theorem fraction_bounds (α : Type) [Fintype α] (hq : 2 ≤ q) :
    0 < fraction α q ∧ fraction α q < 1 := by
  have hn := cost_nonneg α hq
  have hd : 0 < 2 * (1 + cost α q) := by linarith
  exact ⟨one_div_pos.mpr hd, (div_lt_one hd).mpr (by linarith)⟩

theorem fraction_limit (α : Type) [Fintype α] (hq : 2 ≤ q) :
    fraction α q * cost α q < 1 - fraction α q := by
  have hp := cost_nonneg α hq
  have he : fraction α q * (1 + cost α q) = 1/2 := by
    rw [fraction]
    field_simp
  linarith

theorem fraction_margin (hn : 2 ≤ Fintype.card α) (hq : Fintype.card α ≤ q)
    (H : Index α) :
    fraction α q * ((count α:ℝ) * N H.val q * gap H.val q) < 1 - fraction α q := by
  have ht := hn.trans hq
  have hs : (0:ℝ) ≤ size α q := by unfold size; positivity
  refine lt_of_le_of_lt ?_ (fraction_limit α ht)
  apply mul_le_mul_of_nonneg_left _ (fraction_bounds α ht).1.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (N_le H.val q) (by positivity))
    (gap_le H.val q) (gap_pos H.property (all_fit hq _)).le (mul_nonneg (by positivity) hs)

variable [DecidableEq α]

theorem fraction_separates (hd : ∀ i, 0 < d i) (hn : 2 ≤ Fintype.card α)
    (hq : Fintype.card α ≤ q) (H : Index α) :
    fraction α q / (ambient d:ℝ) * gap H.val q <
      (1 - fraction α q) * (count α:ℝ)⁻¹ * (N H.val q:ℝ)⁻¹ := by
  have hq2 := hn.trans hq
  let : NeZero q := ⟨by omega⟩
  have hR : (0:ℝ) < count α := by exact_mod_cast count_pos hn
  have hN : (0:ℝ) < N H.val q := by exact_mod_cast N_positive (q := q) H.property
  have hD : (1:ℝ) ≤ ambient d := by exact_mod_cast (show 1 ≤ ambient d from ambient_pos hd)
  have hD' : (0:ℝ) < ambient d := lt_of_lt_of_le zero_lt_one hD
  have he := (fraction_margin hn hq H).trans_le
    (le_mul_of_one_le_right (sub_nonneg.mpr (fraction_bounds α hq2).2.le) hD)
  field_simp
  linarith only [he]

end
end PartitionClasses.Labels.Joint
