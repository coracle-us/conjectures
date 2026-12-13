import Quantum.Small

/-!
# First ideals in independent local factors

The variable x indexes the second cyclotomic factor, y the 2p factor and
c i the index 2 p^(i+2). The exponents use all compositions of r.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Quantum
open Finset
variable {m r p e n i j k a b : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
variable {x y : R} {c : ℕ → R} {z : ℕ → ℕ}


def higher (c : ℕ → R) (p n : ℕ) (u : ℕ → ℕ) :=
  ∏ i ∈ range n, c i ^ u (idx p (i+2))

def value (x y : R) (c : ℕ → R) (p n r m : ℕ) (z : ℕ → ℕ) :=
  x ^ expense r m z 2 * y ^ expense r m z (2*p) * higher c p n (expense r m z)

def profile (x y : R) (c : ℕ → R) (p n r m : ℕ) : Ideal R :=
  Ideal.span {d | ∃ z, pref z m = r ∧ d = value x y c p n r m z}

def corner (x y : R) (r m p k : ℕ) :=
  x ^ (initial r m 2 + k*(m-r+k)) * y ^ (r-p-k)

def corners (x y : R) (r m p : ℕ) : Ideal R :=
  Ideal.span {d | ∃ k, k ≤ r-p ∧ d = corner x y r m p k}

lemma profile_le {I : Ideal R} :
    profile x y c p n r m ≤ I ↔ ∀ z, pref z m = r → value x y c p n r m z ∈ I := by
  rw [profile, Ideal.span_le]
  constructor
  · exact fun h z hz => h ⟨z,hz,rfl⟩
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz

lemma init_dvd (m r e : ℕ) (z : ℕ → ℕ) :
    initial r m e ≤ expense r m z e := by
  unfold initial expense
  by_cases he : e = 0
  · simp [he]
  apply sum_le_sum
  intro j _
  have h : digits z e j ≤ (j+1)*(e-1) := by
    unfold digits pref
    calc
      _ ≤ ∑ _i ∈ range (j+1), (e-1) := sum_le_sum fun i _ => by
        have : z i % e < e := Nat.mod_lt _ (Nat.pos_of_ne_zero he)
        omega
      _ = _ := by simp
  have hb : (digits z e j + j)/e < j+1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero he)]
    have hx : (j+1) * (e-1) + (j+1) = (j+1)*e := by
      nth_rw 2 [← mul_one (j+1)]
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  omega

lemma idx_big (hp : 2 ≤ p) (i : ℕ) : 2*p*2 ≤ idx p (i+2) := by
  have hx : p^2 ≤ p^(i+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hy : p*2 ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_left p hp
  unfold idx
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans hy hx)

lemma far_zero (hi : r < 2*p) (hp : 2 ≤ p) (hm : r ≤ m)
    (hk : 2*k < r) (i : ℕ) : expense r m (test r k) (idx p (i+2)) = 0 := by
  have he := idx_big hp i
  apply sum_eq_zero
  intro j hj
  rw [small_parts (test_total hk hm) (by omega : r < idx p (i+2))
      (mem_range.mp hj).le, prefix_test hk]
  by_cases h : j < r
  · rw [Nat.div_eq_of_lt (by omega : r+j < idx p (i+2))]
    exact Nat.zero_sub _
  rw [ite_eq_right (by omega : j ≠ 0), min_eq_left (by omega : r ≤ j+2*k), Nat.sub_self]

lemma value_test (hi : r < 2*p) (lo : p < r) (hp : 2 ≤ p) (hm : r ≤ m)
    (hk : k ≤ r-p) (x y : R) (c : ℕ → R) (n : ℕ) :
    value x y c p n r m (test r k) = corner x y r m p k := by
  have h : 2*k < r := by omega
  rw [value, corner, test_cost h hm, test_high hm lo hi hk]
  have hz : higher c p n (expense r m (test r k)) = 1 := by
    apply prod_eq_one
    intro i _
    rw [far_zero hi hp hm h i, pow_zero]
  rw [hz, mul_one]

lemma reduce_cost (hi : r < 2*p) (lo : p < r) (hm : r ≤ m)
    (hz : pref z m = r) (x y : R) (c : ℕ → R) (n : ℕ) :
    corner x y r m p (min (paired m z) (r-p)) ∣ value x y c p n r m z := by
  have hx := min_le_left (paired m z) (r-p)
  have h1 := cost_bound hm hz
  have he := high_cost hm lo hi hz
  have h2 := Nat.mul_le_mul hx (Nat.add_le_add_left hx (m-r))
  rw [corner,value]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow x (by omega))
      (pow_dvd_pow y (by omega))) _

theorem profile_exact (hi : r < 2*p) (lo : p < r) (hp : 2 ≤ p) (hm : r ≤ m)
    (x y : R) (c : ℕ → R) (n : ℕ) :
    profile x y c p n r m = corners x y r m p := by
  apply le_antisymm
  · rw [profile_le]
    intro z hz
    have a : corner x y r m p (min (paired m z) (r-p)) ∈ corners x y r m p :=
      Ideal.subset_span ⟨_,min_le_right _ _,rfl⟩
    exact Ideal.mem_of_dvd _ (reduce_cost hi lo hm hz x y c n) a
  · rw [corners,Ideal.span_le]
    rintro _ ⟨k,hk,rfl⟩
    exact Ideal.subset_span ⟨test r k, test_total (by omega) hm,
      (value_test hi lo hp hm hk x y c n).symm⟩

end Quantum

