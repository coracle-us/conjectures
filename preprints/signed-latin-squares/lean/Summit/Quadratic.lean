import Summit.Floors
/-! Quadratic lower bounds from individual ceiling terms. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

variable {p x a : ℕ}

lemma linear_rise (hp : 5 ≤ p) (x : ℕ) : 3*x ≤ 4*(x-rise p x)+3 := by
  have hd : (x-1)/(p-1) ≤ (x-1)/4 := Nat.div_le_div_left (by omega) (by decide)
  rw [rise]
  split <;> omega

lemma quad (hp : 5 ≤ p) (a x : ℕ) :
    3*a*a+6*a*x ≤ 8*surplus p a x+9*a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [surplus,sum_range_succ,← surplus]
    have ht := linear_rise hp (x+a)
    nlinarith only [ih,ht]

lemma quad_zero (hp : 5 ≤ p) (ha : 0 < a) : 3*a*a+6 ≤ 8*surplus p a 0+9*a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hs : surplus p a.succ 0=surplus p a 1 := by
    rw [surplus,sum_range_succ',surplus]
    simp [Nat.add_comm 1]
  rw [hs,Nat.succ_eq_add_one]
  nlinarith only [quad hp a 1]

lemma five_zero (hp : 5 ≤ p) : surplus p 5 0 = 6 := by
  have h (i : ℕ) (hi : i ≤ 4) (h0 : 0 < i) : rise p i = 1 := by
    rw [rise,ite_eq_right h0.ne',Nat.div_eq_of_lt (show i-1 < p-1 by omega)]
  rw [surplus]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [h 4 (by decide) (by decide),h 3 (by decide) (by decide),
    h 2 (by decide) (by decide),h 1 (by decide) (by decide)]
  simp

variable [Fact p.Prime]

lemma fact_lt (hp : 5 ≤ p) (hx : 0 < x) : 4*fac p x < x :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ p-1 by omega))
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hx.ne')

omit [Fact p.Prime] in
lemma fac_zero (p : ℕ) : fac p 0 = 0 := by simp [fac]

lemma fact_le (hp : 5 ≤ p) (x : ℕ) : 4*fac p x ≤ x := by
  by_cases hx : 0 < x
  · exact (fact_lt hp hx).le
  · rw [show x=0 by omega,fac_zero,mul_zero]

lemma quad_full (hp : 5 ≤ p) (ha : 1 ≤ a) (x : ℕ) :
    3*a*a+6+8*a*fac p x ≤ 8*surplus p a x+9*a := by
  by_cases hx : x=0
  · rw [hx,fac_zero,mul_zero,add_zero]
    exact quad_zero hp ha
  · have hf := fact_lt hp (show 0 < x by omega)
    have he : 4*fac p x+1 ≤ x := hf
    have h1 := Nat.mul_le_mul_left a he
    nlinarith only [h1,ha,quad hp a x, Nat.zero_le (a*fac p x)]

lemma quad_medium (hp : 5 ≤ p) (ha : 5 ≤ a) (x : ℕ) :
    10*a-2+8*a*fac p x ≤ 8*surplus p a x := by
  by_cases he : 6 ≤ a
  · have ht : 19*a ≤ 3*a*a+6 := by nlinarith
    have := quad_full hp (by omega : 1 ≤ a) x
    omega
  rw [show a=5 by omega]
  by_cases hx : x=0
  · rw [hx,fac_zero,five_zero hp]
  · have ht := quad hp 5 x
    have hf := fact_lt hp (show 0 < x by omega)
    omega

lemma quad_large (hp : 5 ≤ p) (ha : 9 ≤ a) (x : ℕ) :
    a*a+4*a*fac p x ≤ 4*surplus p a x := by
  have ht : 2*(a*a)+9*a ≤ 3*a*a+6 := by nlinarith
  have h := quad_full hp (by omega : 1 ≤ a) x
  nlinarith only [ht,h]

end Summit
