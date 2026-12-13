import Positive.Next
/-!
# Simultaneous precision gain at the evaluation point
-/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

lemma higher {p a m i c d r : ℕ} [Fact p.Prime] (e : a*p+m=c*p+d) (hm : r ≤ order p c d) (hi : r ≤ c+i) :
    (p:ℤ)^r ∣ (input p a m).coeff i := by
  obtain ⟨R,hR⟩ := circuit_jet p c d
  have hz := zoom_mem_coeff (1-(m:ℤ)) hR i
  rw [map_sub,map_mul,map_pow,map_natCast,coeff_sub,← C_eq_natCast,
    ← map_pow,coeff_C_mul,zoom_coeff p (1-m) R,← mul_assoc,← pow_add] at hz
  rw [input,e]
  have hd := dvd_trans (pow_dvd_pow (p:ℤ) hm) hz
  have he : (p:ℤ)^r ∣ (p:ℤ)^(c+i) * (taylor (1-m:ℤ) R).coeff i :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  exact (dvd_sub_left he).mp hd

variable {p a m k r t l b c d : ℕ} [hp : Fact p.Prime]

lemma cancel_loss {c z : ℤ} (hc : ¬ (p:ℤ)^(l+1) ∣ c)
    (h : (p:ℤ)^(r+l) ∣ c*z) : (p:ℤ)^r ∣ z := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  induction l generalizing c with
  | zero =>
    rw [zero_add,pow_one] at hc
    exact hp'.pow_dvd_of_dvd_mul_left r hc (by simpa using h)
  | succ l ih =>
    by_cases hd : (p:ℤ) ∣ c
    · obtain ⟨v,rfl⟩ := hd
      rw [pow_succ',mul_dvd_mul_iff_left hp'.ne_zero] at hc
      rw [← add_assoc,pow_succ',mul_assoc,mul_dvd_mul_iff_left hp'.ne_zero] at h
      exact ih hc h
    · exact hp'.pow_dvd_of_dvd_mul_left r hd ((pow_dvd_pow _ (by omega :
        r ≤ r+(l+1))).trans h)

def q (p a m k : ℕ) := input p a m /ₘ full a k
def value (a k : ℕ) := factor a * (-(a:ℤ)-1)^k
def top (p a m k : ℕ) := (input p a m).coeff (tri a+k)

lemma congr_eval (ha : a ≤ p) (hl : 1 ≤ m) (hm : m ≤ p) (hk : k ≤ a+m-p)
    (hc : ¬(p:ℤ)^(l+1) ∣ loss a k) (hr : r+l ≤ a*p+m) :
    (input p a m).eval (-(a:ℤ)) ≡ value a k * (q p a m k).eval (-(a:ℤ))
      [ZMOD (p:ℤ)^r] := by
  have h := cancel_loss hc
    (remainder (full_monic a k) _ (full_dvd ha hl hm hk hr) (-(a:ℤ)))
  have he := congrArg (eval (-(a:ℤ))) (modByMonic_add_div (input p a m) (full a k))
  rw [eval_add,eval_mul,full_eval] at he
  rw [← he,value,q]
  simpa using (Int.modEq_zero_iff_dvd.mpr h).add_right
    ((factor a * (-(a:ℤ)-1)^k) * (input p a m /ₘ full a k).eval (-(a:ℤ)))

lemma digit_quotient (e : a*p+m=c*p+d) (ho : t ≤ order p c d) (ht : t ≤ c+(tri a+k)+1) :
    (q p a m k).eval (-(a:ℤ)) ≡ top p a m k [ZMOD (p:ℤ)^t] := by
  unfold q top
  rw [← full_degree]
  apply constant_quotient (full_monic a k)
  intro i hi
  rw [full_degree] at hi
  exact higher e ho (by omega)

theorem digit (ha : a ≤ p) (hl : 1 ≤ m) (hm : m ≤ p) (hk : k ≤ a+m-p)
    (hc : ¬(p:ℤ)^(l+1) ∣ loss a k) (hb : (p:ℤ)^b ∣ value a k)
    (hn : b+t+l ≤ a*p+m) (e : a*p+m=c*p+d) (ho : t ≤ order p c d) (ht : t ≤ c+(tri a+k)+1) :
    (input p a m).eval (-(a:ℤ)) ≡ value a k * top p a m k [ZMOD (p:ℤ)^(b+t)] := by
  apply (congr_eval ha hl hm hk hc hn).trans
  rw [Int.modEq_iff_dvd,← mul_sub,pow_add]
  exact mul_dvd_mul hb (Int.modEq_iff_dvd.mp (digit_quotient e ho ht))

theorem divisor (ha : a ≤ p) (hl : 1 ≤ m) (hm : m ≤ p) (hk : k ≤ a+m-p)
    (hc : ¬(p:ℤ)^(l+1) ∣ loss a k) (hb : (p:ℤ)^b ∣ value a k)
    (hn : b+t+l ≤ a*p+m) (e : a*p+m=c*p+d) (ho : t ≤ order p c d) (ht : t ≤ c+(tri a+k)) :
    (p:ℤ)^(b+t) ∣ (input p a m).eval (-(a:ℤ)) := by
  have h := digit ha hl hm hk hc hb hn e ho (by omega)
  apply Int.modEq_zero_iff_dvd.mp
  apply h.trans
  rw [Int.modEq_zero_iff_dvd,pow_add]
  exact mul_dvd_mul hb (higher e ho ht)

end Positive
