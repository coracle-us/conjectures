import Partitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Exact count of the seven-block antichain

Take the seventh finite difference of the coloring identity. The
difference of j-th falling factorials at zero is 7! for j = 7 and
zero otherwise. We use natural-number equalities on both sides.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
open Finset

private theorem difference_seven (j : ℕ) :
    7 * (6:ℕ).descFactorial j + 35 * (4:ℕ).descFactorial j +
    21 * (2:ℕ).descFactorial j + (0:ℕ).descFactorial j +
    5040 * (if j = 7 then 1 else 0) =
    (7:ℕ).descFactorial j + 21 * (5:ℕ).descFactorial j +
    35 * (3:ℕ).descFactorial j + 7 * (1:ℕ).descFactorial j := by
  by_cases h : j ≤ 7
  · interval_cases j <;> decide
  · have z : ∀ m, m ≤ 7 → Nat.descFactorial m j = 0 :=
      fun _ hm => Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [z 6 (by decide),z 4 (by decide),z 2 (by decide),z 0 (by decide),
      z 7 (by decide),z 5 (by decide),z 3 (by decide),z 1 (by decide),show j ≠ 7 by omega]

theorem count_seven (α : Type) [Fintype α] :
    7 * 6 ^ Fintype.card α + 35 * 4 ^ Fintype.card α + 21 * 2 ^ Fintype.card α +
    0 ^ Fintype.card α + 5040 * Nat.card {P : Setoid α // blocks P = 7} =
    7 ^ Fintype.card α + 21 * 5 ^ Fintype.card α + 35 * 3 ^ Fintype.card α +
    7 * 1 ^ Fintype.card α := by
  classical
  let _ : Fintype (Setoid α) := Fintype.ofFinite _
  have h := sum_congr (s₁ := (univ : Finset (Setoid α))) rfl
    (fun P _ => difference_seven (blocks P))
  simp only [sum_add_distrib, ← mul_sum, count_colorings, sum_boole,
    Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

theorem seventeen_seven :
    Nat.card {P : Setoid (Fin 17) // blocks P = 7} = 25708104786 := by
  have h := count_seven (Fin 17)
  norm_num at h
  omega

theorem exceeds_dimension :
    (Fintype.card (Fin 17 → Fin 2))^2 < Nat.card {P : Setoid (Fin 17) // blocks P = 7} := by
  rw [seventeen_seven,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide

end PartitionClasses
