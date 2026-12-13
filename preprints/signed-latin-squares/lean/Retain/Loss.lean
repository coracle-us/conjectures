import Retain.Root
/-! Only the multiplicities actually lost can consume the error budget. -/
set_option autoImplicit false
noncomputable section
namespace Retain
open Finset Polynomial Summit
open scoped Nat
variable {p n m k l r h d x w j u i : ℕ}

def fee (p r l : ℕ) (a : ℕ → ℕ) := ∑ j ∈ range r, kept p r l (j+1)*a (j+1)
def last (p r : ℕ) := (r-1)/(p-1)
def rate (p j : ℕ) := 1+padicValNat p j

lemma small (_hp : 2 ≤ p) (r : ℕ) : last p r ≤ r :=
  le_trans (Nat.div_le_self _ _) (Nat.sub_le r _)

lemma support (hp : 2 ≤ p) (r l : ℕ) (a : ℕ → ℕ) :
    fee p r l a = ∑ j ∈ range (last p r), kept p r l (j+1)*a (j+1) := by
  symm
  refine sum_subset (range_mono (small hp r)) ?_
  intro j _ hj
  rw [mem_range,last] at hj
  have hx : r-1 < (j+1)*(p-1) := by
    rw [← Nat.div_lt_iff_lt_mul (by omega)]
    omega
  rw [kept,Bridge.h,show r-(j+1)*(p-1)=0 by omega]
  simp

lemma total_loss (hp : 2 ≤ p) (a : ℕ → ℕ) (r l : ℕ) :
    fee p r 0 a ≤ fee p r l a + l*(∑ j ∈ range (last p r), a (j+1)) := by
  rw [support hp,support hp _ l,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  unfold kept
  omega

variable [hp : Fact p.Prime]

lemma sum_rate (p d : ℕ) [Fact p.Prime] :
    ∑ j ∈ range d, rate p (j+1) = d+fac p d := by
  induction d with
  | zero => simp [fac_zero]
  | succ d ih =>
    rw [sum_range_succ,ih,rate,fac,fac,Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero d) (Nat.factorial_ne_zero d)]
    simp only [Nat.succ_eq_add_one]
    omega

lemma budget (hp5 : 5 ≤ p) (hn : 0 < n) :
    last p (n-1) + fac p (last p (n-1)) + fac p n + 1 ≤ n := by
  have hd : last p (n-1) ≤ (n-1-1)/4 := Nat.div_le_div_left (by omega) (by decide)
  have h1 := fact_le hp5 (last p (n-1))
  have h2 := fact_lt hp5 hn
  omega

lemma room_budget (hp5 : 5 ≤ p) (hn : 0 < n) :
    last p (n-1) + fac p (last p (n-1)) + room p n ≤ n := by
  have := budget hp5 hn
  change _ + max (fac p n+1) (n-last p (n-1)-fac p (last p (n-1))) ≤ n
  omega

lemma net (hp5 : 5 ≤ p) (hn : 0 < n) (hk : n ≤ k) {a : ℕ → ℕ}
    (ha : ∑ j ∈ range (last p (n-1)), a (j+1) ≤ last p (n-1)+fac p (last p (n-1))) :
    room p n+fee p (n-1) 0 a ≤ k+fee p (n-1) (k/n) a := by
  have h1 := total_loss (p:=p) (by omega) a (n-1) (k/n)
  have h2 := room_budget hp5 hn
  have h3 : 1 ≤ k/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hk)
  have h4 := Nat.mul_le_mul_left (k/n) (show
      (∑ j ∈ range (last p (n-1)), a (j+1)) + (room p n) ≤ n by omega)
  rw [mul_add] at h4
  have h5 := Nat.le_mul_of_pos_left (room p n) h3
  have h6 := Nat.div_mul_le_self k n
  omega

end Retain
