import Cube.Digit
/-! The second input in the first-digit test. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
open Leading
variable {R S : Type} [CommRing R] [CommRing S] {φ : ℤ[X] →+* R}
variable {x a b : R} {l : List ℕ}

variable [hp : Fact p.Prime]

lemma nat_fp (hc : (p:R)=0) (m : ℕ) : (m:R)^p = m := by
  nontriviality R
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hc
  induction m with
  | zero => rw [Nat.cast_zero,zero_pow hp.out.ne_zero]
  | succ m ih => rw [Nat.cast_succ,add_pow_char,ih,one_pow]

lemma fp (hc : (p:R)=0) (a b : R) : (a+b)^p = a^p+b^p := by
  nontriviality R
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hc
  exact add_pow_char _ _ _

lemma one_fp (hc : (p:R)=0) (a : R) : (1+a)^p=1+a^p := by rw [fp hc,one_pow]

lemma P3_exact : P 3=1+4*(X:ℤ[X])+3*X^2 := by
  rw [P,order_three,show Nat.choose 3 2=3 by decide,reflect_add,reflect_add,
    reflect_monomial,show (4:ℤ[X])=C 4 by norm_num,show (3:ℤ[X])=C 3 by norm_num,
    reflect_C_mul,reflect_C_mul,reflect_monomial]
  conv_lhs => rhs;rhs;rw [← pow_one (X:ℤ[X]),reflect_monomial]
  rw [revAt_le (by decide : 3 ≤ 3),revAt_le (by decide : 2 ≤ 3),revAt_le (by decide : 1 ≤ 3)]
  norm_num

lemma high_fp (hc : (p:R)=0) (hx : IsNilpotent (φ X))
    (hr : (φ X)^((k-2)*p) = 0) (n : ℕ) : (H (φ ∘ P) k n)^p = 1 := by
  apply kill_pow (zero_nil hc) _ ((profile hx).order k n) hc
  rwa [← pow_mul]

lemma H3_fp (hc : (p:R)=0) (hr : φ X^(2*p)=0) (n : ℕ) :
    (H (φ ∘ P) 3 n)^p = 1 + 4*φ X^p := by
  have hx : IsNilpotent (φ X) := ⟨_,hr⟩
  have h := profile hx
  induction n with
  | zero =>
    rw [(third_units h).2.2,Function.comp_apply,P3_exact,_root_.map_add,_root_.map_add,
      _root_.map_mul,_root_.map_mul,_root_.map_pow,_root_.map_one,_root_.map_ofNat,
      _root_.map_ofNat,fp hc,one_fp hc,mul_pow,mul_pow,← pow_mul,hr,mul_zero,add_zero]
    have ht : (4:R)^p=4 := by simpa using nat_fp hc 4
    rw [ht]
  | succ n ih =>
    rw [H_step h.unit,mul_pow,ih,high_fp hc hx (k:=4) hr,one_mul]

lemma ratio (hc : (p:R)=0) (hx : IsNilpotent (φ X)) (m : ℕ) :
    Cumulants.mDiff p (φ ∘ P) m = (1-φ X^(p-1))^m *
      φ (reflect (p.choose 2) ((AlonTarsiOrders.circuitPolyStar p).comp (X+(m:ℤ[X])))) := by
  have h := (profile hx).unit m
  rw [Cumulants.mDiff,Function.comp_apply,Nat.add_comm m p,P_shift hc,
    mul_comm _ ((1-φ X^(p-1))^m),← mul_assoc]
  exact Ring.mul_inverse_cancel_right _ _ h

end Cube
