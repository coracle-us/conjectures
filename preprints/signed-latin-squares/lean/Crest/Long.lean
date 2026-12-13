import Crest.Short
/-! Linear gain at every higher rotation level. -/
set_option autoImplicit false
noncomputable section
namespace Crest
open Finset Equiv Polynomial AlonTarsiOrders
open Rotation (Space encode fixed zoom)
open Summit
open scoped Nat

variable {p k q a x : ℕ} [hp : Fact p.Prime]

omit hp in
lemma cubic (hp5 : 5 ≤ p) (hk : 2 ≤ k) : 8*(k+1)+27 ≤ 3*p^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_two]; nlinarith
  | succ k hk ih => rw [pow_succ];nlinarith

omit hp in
lemma long_single (hp5 : 5 ≤ p) : 3*p+1 ≤ surplus p p 0+10 := by
  by_cases h : 7 ≤ p
  · have h1 := quad_zero hp5 (show 0 < p by omega)
    have h2 : 33*p ≤ 3*p*p+84 := by nlinarith
    omega
  interval_cases p
  · rw [five_zero hp5]
  · have := six_zero hp5
    omega

lemma long_base (hp5 : 5 ≤ p) (hk : 0 < k) (hq : 0 < q) :
    (k+1)*(p^k*q)+p^k*fac p q+1+2*(p^k*q) ≤ surplus p (p^k*q) 0 + p^k + 10 := by
  have hm : 5 ≤ p^k := hp5.trans (Nat.le_self_pow hk.ne' p)
  have ha := Nat.le_mul_of_pos_right (p^k) hq
  have h0 := quad_zero hp5 (show 0 < p^k*q by omega)
  have h1 := Nat.mul_le_mul_left (p^k) (show 4*fac p q+1 ≤ q from fact_lt hp5 hq)
  by_cases he : 2 ≤ k
  · have h2 : 8*(k+1)+27 ≤ 3*(p^k*q) :=
      (cubic hp5 he).trans (Nat.mul_le_mul_left _ ha)
    have h3 := Nat.mul_le_mul_right (p^k*q) h2
    nlinarith only [h0,h1,h3,hm]
  have he' : k=1 := by omega
  subst k
  simp only [pow_one] at *
  by_cases hq1 : q=1
  · subst q
    rw [mul_one,zero_small (show 1 < p by omega),mul_zero]
    have := long_single hp5
    omega
  have h2 := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
  by_cases h11 : 11 ≤ p*q
  · have h3 : 43*(p*q) ≤ 3*(p*q)*(p*q)+118 := by nlinarith only [h11]
    nlinarith only [h0,h1,h3,hp5]
  have hq2 : q=2 := by nlinarith
  subst q
  rw [zero_small (show 2 < p by omega)]
  have hp' : p=5 := by omega
  subst p
  omega

def demand (p k q x : ℕ) := load p k q x + (p^k-1)*(load p k q x-1)

lemma cost_eq (k : ℕ) (hq : 0 < q) (x : ℕ) :
    demand p k q x + p^k = (k+1)*(p^k*q)+p^k*fac p q + p^k*fac p x + 1 := by
  have h1 := pow_pos hp.out.pos k
  have h2 : 0 < load p k q x := by unfold load; positivity
  have h3 : demand p k q x = p^k*(load p k q x-1)+1 := by
    rw [demand,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left (load p k q x-1) h1
    omega
  rw [h3,Nat.mul_sub,mul_one]
  have h4 := Nat.le_mul_of_pos_right (p^k) h2
  have h5 : p^k * load p k q x = (k+1)*(p^k*q)+p^k*fac p q+p^k*fac p x := by
    unfold load
    ring
  omega

lemma long_many (hp5 : 5 ≤ p) (hk : 0 < k) (hq : 0 < q) (x : ℕ) :
    5*(demand p k q x+2*(p^k*q))+2*x ≤ 5*(surplus p (p^k*q) x+10) := by
  have hm : 5 ≤ p^k := hp5.trans (Nat.le_self_pow hk.ne' p)
  have ha := Nat.le_mul_of_pos_right (p^k) hq
  have h1 := net_gain hp5 (show 2 ≤ p^k*q by omega) ha x
  rw [mul_assoc 5] at h1
  have h2 := cost_eq (p:=p) k hq x
  have h3 := long_base hp5 hk hq
  omega

end Crest
