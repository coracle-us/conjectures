import Cube.Faces
/-! The leading ratio gives an actual coefficient after clearing the other product. -/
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

open AlonTarsiOrders CubeSheet
variable {d r i q : ℕ} {z : ℤ}

def Y (p m : ℕ) (l : List ℕ) :=
  (grid p circuitPolyStar l m).1 - (grid p circuitPolyStar l m).2

def qv (p k : ℕ) (l : List ℕ) := p^k*l.prod

lemma ratio_grid (hx : IsNilpotent (φ X)) (p m : ℕ) (l : List ℕ) :
    φ (grid p P l m).1 = val (act (steps p l) (seq hx) m)*φ (grid p P l m).2 := by
  induction l generalizing m with
  | nil => simp [grid,steps,act_one,val_seq]
  | cons u l ih =>
    rw [steps,act_mul,act_A,val_minus,grid,_root_.map_mul,_root_.map_mul,ih,ih m]
    generalize act (steps p l) (seq hx) m = v
    linear_combination -val (act (steps p l) (seq hx) (m+p*u)) *
      φ (grid p P l (m+p*u)).2 * φ (grid p P l m).2 *
      Ring.mul_inverse_cancel _ (valU v)

lemma top_lift {a : ℤ[X]} (hr : φ X^(d+1)=0) (h : X ∣ (a:ℤ[X])-1) :
    φ X^d*φ a=φ X^d := by
  obtain ⟨t,ht⟩ := h
  have he := congrArg φ ht
  rw [_root_.map_sub,_root_.map_one,_root_.map_mul] at he
  rw [pow_succ] at hr
  linear_combination φ X^d*he + φ t*hr

variable [hp : Fact p.Prime]

lemma qv_ord (hl : l.prod ≠ 0) (k : ℕ) :
    padicValNat p (qv p k l) = k+padicValNat p l.prod := by
  rw [qv,padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hl,padicValNat.pow,
    padicValNat.self hp.out.one_lt,mul_one]

lemma return_image (hd : Digit p k d z) (hk : 2 ≤ k) (hj : 1 ≤ d) (hb : d+3 ≤ 2*p+k-1)
    (hl : l.length=k+1) (hm : l.prod ≠ 0) (hr : φ X^(d+1)=0)
    (hn : (p:R)^(k+padicValNat p l.prod+1)=0) (m : ℕ) :
    φ (reflect (weights p l m).1 (Y p m l) -
      C ((qv p k l:ℤ)*z)*X^d) = 0 := by
  obtain ⟨hf,hg⟩ := faces p m l
  have he := ratio_grid (φ:=φ) ⟨_,hr⟩ p m l
  rw [hd.transfer (by omega) hj hb hl hm hr hn] at he
  rw [Y,reflect_sub,hf.2.1,← balance_degree (by omega : 3 ≤ l.length),hg.2.1,
    _root_.map_sub,_root_.map_sub,he,_root_.map_mul,← @Int.cast_id ((qv p k l:ℤ)*z),C_eq_intCast,_root_.map_intCast,
    _root_.map_pow,Int.cast_mul,Int.cast_natCast,qv]
  linear_combination ((p^k*l.prod:ℕ):R)*z * top_lift hr hg.2.2

theorem descending (hd : Digit p k d z) (hk : 2 ≤ k) (hj : 1 ≤ d) (hb : d+3 ≤ 2*p+k-1)
    (hs : d ≤ 2*p) (hl : l.length=k+1) (hm : l.prod ≠ 0) (m : ℕ) (hi : i ≤ d) :
    (p:ℤ)^(padicValNat p (qv p k l)+1) ∣ (Y p m l).coeff ((weights p l m).1-i) -
      (if i=d then (qv p k l:ℤ)*z else 0) := by
  let Q := p^(k+padicValNat p l.prod+1)
  have hn : (p:ringAt Q (d+1))^(k+padicValNat p l.prod+1)=0 := by
    rw [← Nat.cast_pow]
    exact cut_q Q (d+1)
  have he := read_cut (return_image hd hk hj hb hl hm (cut_X Q _) hn m) (Nat.lt_succ_of_le hi)
  have hb' := space (p:=p) (by omega : 3 ≤ l.length) hm m
  rw [coeff_sub,coeff_reflect,revAt_le (hi.trans (hs.trans hb')),coeff_C_mul_X_pow] at he
  rw [qv_ord hm,← Nat.cast_pow]
  exact he

end Cube
