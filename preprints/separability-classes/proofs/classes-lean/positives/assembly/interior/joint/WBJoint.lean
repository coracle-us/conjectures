import Conversion

/-!
# A common finite-dimensional family for all labels

With n sites and K nonempty ideals, each local dimension can be
n ⌈(K−1)^(1/n)⌉. The same states and channels work for every pair of
labels. The field list in `Joint.Family` gives the exact assertions.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}

theorem count_and_fraction (α : Type) [Fintype α] :
    count α = Nat.card (Ideal α) - 1 ∧
    fraction α (Fintype.card α) =
      1 / (2 * (1 + ((Nat.card (Ideal α) - 1 : ℕ) : ℝ) *
        (Fintype.card α:ℝ) ^ Fintype.card α *
        ((Fintype.card α:ℝ) - 2 + Nat.card (Setoid α)))) := by
  exact ⟨count_eq α, by rw [fraction, cost, size, upperGap, count_eq]⟩

theorem full_assignment {q : ℕ} (hn : 2 ≤ Fintype.card α) (hq : Fintype.card α ≤ q)
    (hd : ∀ i, 0 < d i) (he : FullSlots d q)
    (hc : Nat.card (Ideal α) - 1 ≤ ∏ i, d i / q) :
    ∃ A Φ, Family d A Φ := by
  let : NeZero q := ⟨by omega⟩
  let : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [← count_eq] at hc
  obtain ⟨c⟩ := assignment_exists hc
  exact ⟨_, _, family hd hn hq he c⟩

theorem joint_balanced (hn : 2 ≤ Fintype.card α) {m : ℕ}
    (hm : count α ≤ m^Fintype.card α) :
    ∃ A Φ, Family (uniform α (Fintype.card α * m)) A Φ := by
  let : NeZero (Fintype.card α) := ⟨by omega⟩
  let : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hp : 0 < m := by
    by_contra! hn'
    have h := (count_pos hn).trans_le hm
    rw [Nat.eq_zero_of_le_zero hn', zero_pow (by omega : Fintype.card α ≠ 0)] at h
    exact lt_irrefl _ h
  obtain ⟨c⟩ := balanced_assignment (q := Fintype.card α) Fintype.card_pos hm
  exact ⟨_, _, family (fun _ => Nat.mul_pos Fintype.card_pos hp) hn le_rfl
    (full_uniform _ Fintype.card_pos) c⟩

theorem joint_theorem (hn : 2 ≤ Fintype.card α) :
    let n := Fintype.card α
    let r := Nat.card (Ideal α) - 1
    let d := uniform α (n * ⌈(r:ℝ) ^ ((n:ℝ)⁻¹)⌉₊)
    ∃ A : States d, ∃ Φ : Channels d, Family d A Φ := by
  have h := joint_balanced hn (side_bound hn)
  unfold side at h
  rw [count_eq] at h
  exact h

theorem family_universal {A : States d} {Φ : Channels d} (h : Family d A Φ) :
    Universal d := fun U hu => ⟨A U, h.density U hu, h.exactProfile U hu⟩

end
end PartitionClasses.Labels.Joint

#print axioms PartitionClasses.Labels.FiniteLOCC.completely_positive
#print axioms PartitionClasses.Labels.closed_product_obstruction
#print axioms PartitionClasses.Labels.Joint.family
#print axioms PartitionClasses.Labels.Joint.joint_theorem
