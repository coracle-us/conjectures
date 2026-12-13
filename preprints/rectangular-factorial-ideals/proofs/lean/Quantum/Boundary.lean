import Quantum.Count

/-! # Exact exponent pairs at 2 and 2p -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}

variable {z : ℕ → ℕ}

lemma inc_pref (z : ℕ → ℕ) (j : ℕ) :
    pref z (j+1) = pref z j + z (j+1) := sum_range_succ ..

lemma prefix_test (h : 2*k < r) (j : ℕ) :
    pref (test r k) j = if j=0 then 0 else min r (j+2*k) := by
  induction j with
  | zero => simp [pref,test]
  | succ j ih =>
    rw [inc_pref, ih]
    cases j <;> simp only [test, ite_true, Nat.succ_ne_zero, ite_false] <;>
      (try split_ifs) <;> omega

lemma test_total (h : 2*k < r) (hm : r ≤ m) : pref (test r k) m = r := by
  rw [prefix_test h]
  split <;> omega

lemma test_digits (h : 2*k < r) (j : ℕ) :
    digits (test r k) 2 j = min (r-2*k) j := by
  have e : (fun i => test r k i % 2) = test (r-2*k) 0 := by
    funext i
    unfold test
    split_ifs <;> omega
  rw [digits, e, prefix_test (by omega : 2*0 < r-2*k)]
  split <;> omega

lemma test_cost (h : 2*k < r) (hm : r ≤ m) :
    expense r m (test r k) 2 = initial r m 2 + k*(m-r+k) := by
  rw [← baseline hm h.le, initial, expense]
  have hc : m * k = ∑ _j ∈ range m, k := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [test_digits h]
  omega

lemma small_parts (hz : pref z m = r) (hr : r < e) (hj : j ≤ m) :
    digits z e j = pref z j := by
  unfold digits pref
  refine sum_congr rfl fun i hi => Nat.mod_eq_of_lt ?_
  have h : z i ≤ pref z m :=
    single_le_sum (f := z) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (by have := mem_range.mp hi; omega : i < m+1))
  omega

lemma many_ones (z : ℕ → ℕ) (hj : j ≤ m) :
    pref z j ≤ j + 1 + 2 * paired m z := by
  unfold paired
  have h : parts z 2 j ≤ parts z 2 m := pref_mono _ hj
  have := digit_bound z j
  have hh := divide_prefix z 2 j
  omega

lemma floor_gap (lo : p < r) (hi : r < 2*p) (hj : j < p) :
    (r+j)/(2*p) = if 2*p-r ≤ j then 1 else 0 := by
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

lemma counter (hm : r ≤ m) (lo : p < r) (hi : r < 2*p) (k : ℕ) :
    ∑ j ∈ range m, (if 2*p-r ≤ j ∧ j < p-k then 1 else 0 : ℕ) = r-p-k := by
  have hh : (range m).filter (fun j => 2*p-r ≤ j ∧ j < p-k) = Ico (2*p-r) (p-k) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hh, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

lemma high_cost (hm : r ≤ m) (lo : p < r) (hi : r < 2*p) (hz : pref z m = r) :
    r-p-paired m z ≤ expense r m z (2*p) := by
  rw [← counter hm lo hi (paired m z), expense]
  refine sum_le_sum fun j hj => ?_
  split
  · rename_i hc
    rw [small_parts hz hi (mem_range.mp hj).le, floor_gap lo hi (by omega), ite_eq_left hc.1]
    have := many_ones z (mem_range.mp hj).le
    rw [Nat.div_eq_of_lt (by omega : pref z j + j < 2*p)]
  · exact Nat.zero_le _

lemma test_high (hm : r ≤ m) (lo : p < r) (hi : r < 2*p) (hk : k ≤ r-p) :
    expense r m (test r k) (2*p) = r-p-k := by
  have h : 2*k < r := by omega
  rw [← counter hm lo hi k, expense]
  refine sum_congr rfl fun j hj => ?_
  rw [small_parts (test_total h hm) hi (mem_range.mp hj).le, prefix_test h]
  by_cases hjp : j < p-k
  · rw [floor_gap lo hi (by omega)]
    rw [Nat.div_eq_of_lt (by split <;> omega :
      (if j=0 then 0 else min r (j+2*k)) + j < 2*p)]
    split_ifs <;> omega
  by_cases hjr : r ≤ j+2*k
  · rw [ite_eq_right (by omega : j ≠ 0), min_eq_left hjr]
    split_ifs <;> omega
  rw [ite_eq_right (by omega : j ≠ 0), min_eq_right (by omega : j+2*k ≤ r)]
  rw [Nat.div_eq_of_lt_le (by omega : 1*(2*p) ≤ r+j) (by omega),
    Nat.div_eq_of_lt_le (by omega : 1*(2*p) ≤ j+2*k+j) (by omega)]
  split_ifs <;> omega

end Quantum
