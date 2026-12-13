import Cube.Units
/-! The two first-digit tests suffice to determine the exact error for any step lengths. -/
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

variable {d : ℕ} {z : ℤ}
def Digit (p k d : ℕ) (z : ℤ) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : ℤ[X] →+* R), (p:R) = 0 → φ X^(d+1) = 0 →
    ∃ a b : R, (∀ n, H (Cumulants.mDiff p (φ ∘ P)) k n = a) ∧
      (∀ n, (H (φ ∘ P) (k+1) n)^p = b) ∧ a^(k+1) = (1+(z:R)*φ X^d)*b^k

lemma Digit.inputs (hd : Digit p k d z) (hc : (p:S)=0) (hx : IsNilpotent (φ X))
    (hr : φ X^(d+1)=0) (ψ : R →+* S) :
    ∃ u v : GroupOf S, act (X^k*A p) (reduce ψ ∘ seq hx) = (fun _ => u) ∧
      act (X^(k+1)*C (p:ℤ)) (reduce ψ ∘ seq hx) = (fun _ => v) ∧
      val ((k+1) • u - k • v) = 1+(z:S)*(ψ (φ X))^d := by
  let θ := ψ.comp φ
  have hy : θ X^(d+1)=0 := by rw [RingHom.comp_apply,← _root_.map_pow,hr,_root_.map_zero]
  have ht : IsNilpotent (θ X) := ⟨_,hy⟩
  obtain ⟨u,v,hu,hv,he⟩ := hd θ hc hy
  rw [reduce_seq hx ψ ht]
  refine ⟨act (X^k*A p) (seq ht) 0,act (X^(k+1)*C (p:ℤ)) (seq ht) 0,?_,?_,?_⟩
  · funext n
    apply val_inj
    rw [act_first,act_first,hu,hu]
  · funext n
    apply val_inj
    rw [act_last,act_last,hv,hv]
  · apply combine
    rw [act_first,act_last,hu,hv]
    exact he

variable [hp : Fact p.Prime]

lemma raise (h : (p:R) ∣ a-b) (k : ℕ) : (p:R)^(k+1) ∣ a^(p^k)-b^(p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p k,pow_mul,pow_mul]
    have ht := hp.out.two_le
    have h₁ := pow_dvd_pow_of_dvd ih p
    rw [← pow_mul] at h₁
    have h₂ := mul_dvd_mul_left (p:R) ih
    rw [← pow_succ'] at h₂
    have hd := hp.out.dvd_add_pow_sub_pow_of_dvd _ (b^(p^k)) (r:=(p:R)^(k+1+1))
      ((pow_dvd_pow _ (by nlinarith)).trans h₁) h₂
    rwa [sub_add_cancel] at hd

lemma squared (hr : x^(d+1)=0) (hd : 1 ≤ d) (z : ℤ) (n : ℕ) :
    (1+(z:R)*x^d)^n = 1+(n:R)*z*x^d := by
  have h : ((1+(z:R)*x^d)-1)^2=0 := by
    rw [add_sub_cancel_left,mul_pow,← pow_mul,pow_eq_zero_of_le (by omega) hr,mul_zero]
  rw [pow_sq h,add_sub_cancel_left,mul_assoc]

lemma Digit.transfer (hd : Digit p k d z) (hk : 1 ≤ k) (hj : 1 ≤ d)
    (hb : d+3 ≤ 2*p+k-1)
    (hl : l.length=k+1) (hm : l.prod ≠ 0) (hr : φ X^(d+1)=0)
    (hn : (p:R)^(k+padicValNat p l.prod+1)=0) (m : ℕ) :
    val (act (steps p l) (seq (φ:=φ) ⟨_,hr⟩) m) =
      1 + (((p^k*l.prod:ℕ):R))*z*φ X^d := by
  let ψ := Ideal.Quotient.mk (Ideal.span {(p:R)})
  have hc : (p:_)=ψ 0 := (_root_.map_natCast ψ p).symm.trans
    ((vanish_base _).trans (_root_.map_zero ψ).symm)
  rw [_root_.map_zero] at hc
  have hx : IsNilpotent (φ X) := ⟨_,hr⟩
  obtain ⟨u,v,h,h',he⟩ := hd.inputs hc hx hr ψ
  obtain ⟨b,w,eb,ew,ev⟩ := lift_act (reduce ψ) hk hl hm (seq_stop hx hr hb) h h' m
  have ee : ψ (val w) = ψ ((1+(z:R)*φ X^d)^b) := by
    rw [← val_reduce,ev,val_times,he,_root_.map_pow,_root_.map_add,_root_.map_one,
      _root_.map_mul,_root_.map_intCast,_root_.map_pow]
  have hh := raise (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ee))
    (k+padicValNat p l.prod)
  rw [hn,zero_dvd_iff,sub_eq_zero] at hh
  rw [ew,val_times,hh,← pow_mul,squared hr hj,show b*p^(k+padicValNat p l.prod)=p^k*l.prod by
    rw [pow_add,mul_comm b, mul_assoc,eb]]

end Cube
