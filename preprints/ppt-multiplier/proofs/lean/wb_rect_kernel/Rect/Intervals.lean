import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer overlaps of two partitions of [0,ab)

Each row interval has length b and each column interval length a.
When b+a ≤ ra the column indices hit by a row lie in a string of
at most r consecutive indices. Interchanging a and b does the same
for each column, so i+j modulo r makes every color a matching.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace Rect
open Finset

def overlap (a b i j : ℕ) : ℕ :=
  (Ico (i*b) (i*b+b) ∩ Ico (j*a) (j*a+a)).card

variable {a b r i j k : ℕ}

theorem overlap_swap (a b i j : ℕ) : overlap a b i j = overlap b a j i := by
  unfold overlap
  rw [inter_comm]

theorem overlap_row (ha : 0 < a) (i : Fin a) :
    ∑ j : Fin b, overlap a b i j = b := by
  let S := Ico (i.val*b) (i.val*b+b)
  have hmap (x : ℕ) (hx : x ∈ S) : x/a ∈ range b := by
    rw [mem_range,Nat.div_lt_iff_lt_mul ha,mul_comm b a]
    have h := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (mem_Ico.mp hx).2 h
  have he (j : ℕ) : overlap a b i j = ∑ x ∈ S with x/a = j, (1:ℕ) := by
    rw [←card_eq_sum_ones,overlap]
    congr 1
    ext x
    simp only [S,mem_inter,mem_Ico,mem_filter,Nat.div_eq_iff ha]
    omega
  rw [Fin.sum_univ_eq_sum_range (overlap a b i) b]
  simp_rw [he]
  rw [sum_fiberwise_of_maps_to hmap,←card_eq_sum_ones]
  simp [S]

theorem overlap_column (hb : 0 < b) (j : Fin b) :
    ∑ i : Fin a, overlap a b i j = a := by
  simp_rw [overlap_swap a b]
  exact overlap_row hb j

theorem overlap_hit (h : overlap a b i j ≠ 0) :
    i*b < j*a+a ∧ j*a < i*b+b := by
  obtain ⟨x,hx⟩ := card_ne_zero.mp h
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  rw [mem_Ico] at hi hj
  omega

theorem overlap_gap (h : a+b ≤ r*a) (hj : overlap a b i j ≠ 0)
    (hk : overlap a b i k ≠ 0) : j < k+r := by
  apply Nat.lt_of_mul_lt_mul_right (a := a)
  rw [Nat.add_mul]
  have h₁ := (overlap_hit hj).2
  have h₂ := (overlap_hit hk).1
  omega

theorem match_row (h : a+b ≤ r*a) (hj : overlap a b i j ≠ 0)
    (hk : overlap a b i k ≠ 0) (hc : (i+j)%r = (i+k)%r) : j = k := by
  have he := Nat.ModEq.add_left_cancel' (n := r) (a := j) (b := k) i hc
  exact Nat.le_antisymm (he.le_of_lt_add (overlap_gap h hj hk))
    (he.symm.le_of_lt_add (overlap_gap h hk hj))

theorem match_column (h : b+a ≤ r*b) (hi : overlap a b i j ≠ 0)
    (hk : overlap a b k j ≠ 0) (hc : (i+j)%r = (k+j)%r) : i = k := by
  rw [overlap_swap] at hi hk
  rw [Nat.add_comm i j,Nat.add_comm k j] at hc
  exact match_row h hi hk hc

end Rect
