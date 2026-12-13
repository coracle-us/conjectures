import Mathlib

/-!
# Numerical exponents for rectangular chain products
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}

/-- The sum through and including j. Values beyond m will be immaterial. -/
def pref (z : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range (j + 1), z i

def digits (z : ℕ → ℕ) (e j : ℕ) := pref (fun i => z i % e) j

def parts (z : ℕ → ℕ) (e j : ℕ) := pref (fun i => z i / e) j

def expense (r m : ℕ) (z : ℕ → ℕ) (e : ℕ) :=
  ∑ j ∈ range m, ((r+j)/e - (digits z e j + j)/e)

def initial (r m e : ℕ) := ∑ j ∈ range m, ((r+j)/e - j)

def hooks (r m e : ℕ) := ∑ j ∈ range r, ((m+j)/e - j/e)

def paired (m : ℕ) (z : ℕ → ℕ) := parts z 2 m

def test (r k i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 2*k+1
    else if i ≤ r-2*k then 1 else 0

variable {z : ℕ → ℕ}

lemma pref_mono (z : ℕ → ℕ) (h : j ≤ m) : pref z j ≤ pref z m :=
  sum_le_sum_of_subset (range_mono (by omega))

lemma divide_prefix (z : ℕ → ℕ) (e j : ℕ) :
    pref z j = digits z e j + e * parts z e j := by
  unfold digits parts pref
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (Nat.mod_add_div (z i) e).symm)

lemma lower_pref (z : ℕ → ℕ) (e j : ℕ) : digits z e j ≤ pref z j :=
  Nat.le.intro (divide_prefix z e j).symm

lemma digit_bound (z : ℕ → ℕ) (j : ℕ) : digits z 2 j ≤ j + 1 := by
  have h : digits z 2 j ≤ ∑ _i ∈ range (j + 1), 1 := by
    unfold digits pref
    exact sum_le_sum (fun i _ => by show z i % 2 ≤ 1; omega)
  simpa using h

lemma pairs_le (h : pref z m = r) : 2 * paired m z ≤ r := by
  unfold paired
  have := divide_prefix z 2 m
  omega

lemma two_minimum (z : ℕ → ℕ) (m r : ℕ) :
    initial r m 2 ≤ expense r m z 2 := by
  exact sum_le_sum fun j _ => by have := digit_bound z j; omega


theorem bertrand (h : 3 ≤ r) : ∃ p : ℕ, Nat.Prime p ∧ p < r ∧ r < 2*p := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (r/2) (by omega)
  refine ⟨p,hp,?_,by omega⟩
  by_contra hn
  have he : p = 2 * (r/2) := by omega
  have hk : r/2 ≠ 1 := by omega
  exact Nat.not_prime_mul (by decide) hk (he ▸ hp)

lemma initial_sum (h : r ≤ m) :
    initial r m 2 = ∑ j ∈ range r, (j-j/2) := by
  unfold initial
  rw [← sum_range_add_sum_Ico _ h, ← sum_range_reflect (fun j : ℕ => j-j/2) r]
  rw [sum_eq_zero (s:=Ico r m) (by
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    omega), add_zero]
  exact sum_congr rfl fun j hj => by
    have := mem_range.mp hj
    omega

lemma initial_value (h : r ≤ m) :
    initial r m 2 = (r/2)*((r+1)/2) := by
  rw [initial_sum h]
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have h' : (r.succ + 1) / 2 = (r/2)+1 := by omega
    rw [h', mul_add, mul_one]
    rw [mul_comm ((r+1)/2) (r/2)]
    congr 1
    omega

lemma total_two (h : r ≤ m) :
    initial r m 2 + initial m r 2 = hooks r m 2 := by
  rw [initial_sum h, initial, hooks, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => by
    have := mem_range.mp hj
    omega

lemma baseline (h : r ≤ m) (hk : 2*k ≤ r) :
    m*k + initial (r-2*k) m 2 = initial r m 2 + k*(m-r+k) := by
  rw [initial_value h, initial_value (by omega : r-2*k ≤ m)]
  have h1 : r/2 = (r-2*k)/2+k := by omega
  have h2 : (r+1)/2 = (r-2*k+1)/2+k := by omega
  have h3 : (r-2*k)/2 + (r-2*k+1)/2 + 2*k = r := by omega
  rw [h1,h2]
  calc
    _ = ((r-2*k)/2+k)*((r-2*k+1)/2+k) +
        k*(m-r+k) := by
          have q : m = m-r+((r-2*k)/2 + (r-2*k+1)/2 + 2*k) := by omega
          conv_lhs => lhs; lhs; rw [q]
          ring

lemma cost_bound (h : r ≤ m) (hz : pref z m = r) :
    initial r m 2 + paired m z * (m-r+paired m z) ≤ expense r m z 2 := by
  rw [← baseline h (pairs_le hz), initial, expense]
  have hc : m * paired m z = ∑ _j ∈ range m, paired m z := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have h1 := digit_bound z j
  have h2 : digits z 2 j ≤ digits z 2 m :=
    pref_mono _ (mem_range.mp hj).le
  have h3 := divide_prefix z 2 m
  unfold paired
  omega

end Quantum
