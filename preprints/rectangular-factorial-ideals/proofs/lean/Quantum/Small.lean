import Quantum.Capacity

/-!
# At i the valuation of 2 is two. Deduct the compulsory transpose factors.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}

lemma room (h : 3 ≤ e) (m : ℕ) :
    hooks 3 m e - initial m 3 e =
       (if e ≤ m+1 then 1 else 0) + (if e ≤ m+2 then 1 else 0) +
       (if 2*e ≤ m+2 then 1 else 0) := by
  have he : 0 < e := by omega
  have hx : 1 ≤ (m+1)/e ↔ e ≤ m+1 := by rw [Nat.le_div_iff_mul_le he, one_mul]
  have hy : 1 ≤ (m+2)/e ↔ e ≤ m+2 := by rw [Nat.le_div_iff_mul_le he, one_mul]
  have hz : 2 ≤ (m+2)/e ↔ 2*e ≤ m+2 := Nat.le_div_iff_mul_le he
  have ha : 0 ≤ (m+1)/e := Nat.zero_le _
  have hb : 0 ≤ (m+2)/e := Nat.zero_le _
  have hc : 0 ≤ m/e := Nat.zero_le _
  simp only [hooks,initial,sum_range_succ,range_zero,sum_empty, Nat.zero_div,
    Nat.div_eq_of_lt (by omega : 1 < e), Nat.div_eq_of_lt (by omega : 2 < e),
    add_zero, zero_add, Nat.sub_zero]
  split_ifs <;> omega

lemma threshold_sum (ha : 0 < a) (m n : ℕ) :
    ∑ i ∈ range n, (if a*2^i ≤ m then 1 else 0 : ℕ) ≤ m/a := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  conv_rhs => rw [← card_range (m/a)]
  refine card_le_card fun i hi => ?_
  have hx := (mem_filter.mp hi).2
  have hp : i+1 ≤ 2^i := by
    clear hx hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      omega
  rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le ha, mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ hp) hx

lemma cap_small (m n : ℕ) : cap 3 m 2 n ≤ m-3 := by
  unfold cap ram
  have ht : ∀ i, hooks 3 m (idx 2 (i+2)) - initial m 3 (idx 2 (i+2)) =
       (if 8*2^i ≤ m+1 then 1 else 0) + (if 8*2^i ≤ m+2 then 1 else 0) +
       (if 16*2^i ≤ m+2 then 1 else 0) := by
    intro i
    have hx : idx 2 (i+2) = 8*2^i := by unfold idx; rw [pow_add]; ring
    have h : 0 < 2^i := pow_pos (by decide) _
    rw [hx, room (by omega : 3 ≤ 8 * 2^i), show 2 * (8 * 2^i) = 16 * 2^i by ring]
  simp_rw [ht]
  rw [sum_add_distrib, sum_add_distrib, ite_true]
  have s := threshold_sum (by decide : 0 < 8) (m+1) n
  have t := threshold_sum (by decide : 0 < 8) (m+2) n
  have u := threshold_sum (by decide : 0 < 16) (m+2) n
  omega

theorem capacity (lo : p < r) (hi : r < 2*p) (hp : Nat.Prime p) (m n : ℕ) :
    cap r m p n ≤ m-r := by
  by_cases h : p=2
  · subst p
    rw [show r=3 by omega]
    exact cap_small ..
  exact cap_odd h hp.two_le hi m n

theorem gap (lo : p < r) (hi : r < 2*p) (hp : Nat.Prime p) (hm : r ≤ m) (n : ℕ) :
    cap r m p n < (r-p)*(m-p) := by
  have h := capacity lo hi hp m n
  have : m-p ≤ (r-p)*(m-p) := Nat.le_mul_of_pos_left _ (by omega)
  omega
end Quantum
