import Summit.Quadratic
/-! Six small families arise from just one level of the rotation. -/
set_option autoImplicit false
noncomputable section
namespace Summit
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open scoped Nat

def loss (p n : ℕ) : ℕ :=
  if n=2*p ∨ n=3*p then 2 else
    if n=p ∨ n=p+1 ∨ n=2*p+1 ∨ n=4*p then 1 else 0

variable {p n a x k q : ℕ} [hp : Fact p.Prime]

lemma first_exception (hp5 : 5 ≤ p) (ha : 0 < a) (he : a < 5) (x : ℕ) :
    a+fac p x ≤ surplus p a x + loss p (x+p*a) := by
  have h1 := quad hp5 a x
  rcases Nat.eq_zero_or_pos x with e|hx
  · subst x
    have h0 := quad_zero hp5 ha
    rw [fac_zero,zero_add]
    unfold loss
    interval_cases a <;> split_ifs <;> omega
  have hf := fact_lt hp5 hx
  by_cases h2 : x=1
  · subst x
    unfold loss
    interval_cases a <;> split_ifs <;> omega
  apply le_trans _ (Nat.le_add_right _ _)
  interval_cases a <;> omega

lemma short_order (hp5 : 5 ≤ p) (ha : 0 < a) (x : ℕ) :
    load p 0 a x ≤ surplus p a x + loss p (x+p*a) := by
  have hf := fact_lt hp5 ha
  rw [load,zero_add,one_mul]
  by_cases hl : 5 ≤ a
  · have h := quad_medium hp5 hl x
    have hg := Nat.mul_le_mul_right (fac p x) (show 8 ≤ 8*a by omega)
    omega
  · have h := first_exception hp5 ha (by omega) x
    omega

omit hp in
lemma grows (hp5 : 5 ≤ p) (hk : 2 ≤ k) : 4*(k+1)+1 ≤ p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_two]
    nlinarith
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

lemma large_order (hp5 : 5 ≤ p) (hq : 0 < q)
    (ha : 9 ≤ p^k*q) (hbig : 4*(k+1)+1 ≤ p^k*q) (x : ℕ) :
    p^k * load p k q x ≤ surplus p (p^k*q) x := by
  let A := p^k*q
  have hq' : p^k ≤ A := Nat.le_mul_of_pos_right _ hq
  have ht := quad_large hp5 ha x
  have h1 := Nat.mul_le_mul_left A hbig
  have h2 := Nat.mul_le_mul_left (p^k) (fact_le hp5 q)
  have h3 := Nat.mul_le_mul_right (fac p x) hq'
  rw [load]
  unfold A at h1 h3
  nlinarith only [ht,h1,h2,h3]

lemma other_order (hp5 : 5 ≤ p) (hk : 0 < k) (hq : 0 < q) (x : ℕ) :
    load p k q x + (p^k-1)*(load p k q x-1) ≤ surplus p (p^k*q) x := by
  have hp0 := hp.out.pos
  have hm := pow_pos hp0 k
  have hmq := Nat.le_mul_of_pos_right (p^k) hq
  by_cases ha : 9 ≤ p^k*q
  · have hb : 4*(k+1)+1 ≤ p^k*q := by
      by_cases h : k=1
      · omega
      · exact (grows hp5 (by omega)).trans hmq
    apply le_trans _ (large_order hp5 hq ha hb x)
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (p^k-1)
      (Nat.sub_le (load p k q x) 1)) _)
    rw [add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]
  have h1 : k=1 := by
    by_contra hn
    have := grows hp5 (show 2 ≤ k by omega)
    omega
  subst k
  rw [pow_one] at *
  have h2 : q=1 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
    omega
  subst q
  rw [mul_one,load, mul_one,show fac p 1=0 by simp [fac]]
  have h3 := quad_medium hp5 hp5 x
  have h4 : 1+1 + 0 + fac p x - 1=1+fac p x := by omega
  rw [h4,mul_add,mul_one,Nat.sub_mul,one_mul]
  have h5 := Nat.le_mul_of_pos_left (fac p x) hp0
  rw [mul_assoc 8 p] at h3
  omega
end Summit
