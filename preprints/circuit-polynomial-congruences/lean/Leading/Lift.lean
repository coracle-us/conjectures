import Leading.Seed
/-! H_{p+1} from the ratio P_{p+1}/P_p. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Cumulants (mDiff mDiff_unit)
variable {R : Type} [CommRing R] {x a b : R} {F : ℕ → R}
variable {m n i k r u v p : ℕ}

variable {S : Type} [CommRing S]

lemma map_H (hu : ∀ n, IsUnit (F n)) (ψ : R →+* S) (k m : ℕ) :
    ψ (H F k m) = H (ψ ∘ F) k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    apply ((H_unit hu k m).map ψ).mul_right_cancel
    have hv (n) : IsUnit ((ψ ∘ F) n) := (hu _).map _
    rw [← map_mul,← H_step hu,ih,ih,← H_step hv]

lemma vanish_lift (a y : R) (h : Ideal.Quotient.mk (Ideal.span {a}) y = 0) : a ∣ y :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

lemma vanish_base (a : R) : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

variable [hp : Fact p.Prime]

lemma Profile.initial (h : Profile x F) (hc : (p:R)=0) (hx : x^p=0) :
    F (p+1) = H F (p+1) 0 * F p := by
  have h₁ : H F 1 0 = 1 := by
    change F (0+1) * inverse (F 0) = _
    rw [h.start _ (by decide),h.start _ (by decide),Ring.inverse_one,one_mul]
  have he : newton F 1 0 p = H F (p+1) 0 := by
    unfold newton
    have ht := hp.out.two_le
    rw [prod_eq_single_of_mem (p-1) (mem_range.mpr (by omega))]
    · rw [Nat.sub_add_cancel hp.out.pos,Nat.choose_self,pow_one,show 1+(p-1)+1=p+1 by omega]
    · intro i hi hn
      have he := mem_range.mp hi
      have hd := Nat.cast_dvd_cast (α:=R) (hp.out.dvd_choose_self (Nat.succ_ne_zero i) (by omega))
      rw [hc,zero_dvd_iff] at hd
      exact kill_pow (zero_nil hc) hx (h.near _ _) hd
  have h₂ := H_expand h.unit 1 0 p
  rw [zero_add,he,h₁,mul_one] at h₂
  change H F 0 (p+1) = _ * H F 0 p
  rw [H_step h.unit,h₂]

open Polynomial
variable {φ : ℤ[X] →+* R}

lemma prime_seed (hc : (p:R) = 0) (hx : φ X ^ p = 0) :
    H (φ ∘ P) (p+1) 0 - 1 + 2*φ X^(p-1)=0 := by
  have h := profile (φ:=φ) ⟨p,hx⟩
  have he := h.initial hc hx
  rw [Function.comp_apply,P_ratio hc hx] at he
  have e := (h.unit p).mul_right_cancel he
  rw [← e]
  ring

lemma seed (hx : φ X ^ p = 0) : (p:R) ∣ H (φ ∘ P) (p+1) 0 - 1 + 2*φ X^(p-1) := by
  let ψ := Ideal.Quotient.mk (Ideal.span {(p:R)})
  have h := profile (φ:=φ) ⟨p,hx⟩
  have hc : (p:_)=ψ 0 := (_root_.map_natCast ψ p).symm.trans
    ((vanish_base _).trans (_root_.map_zero ψ).symm)
  have hx' : (ψ.comp φ) X ^ p = 0 := by rw [RingHom.comp_apply,← _root_.map_pow,hx,_root_.map_zero]
  rw [_root_.map_zero] at hc
  apply vanish_lift
  rw [_root_.map_add,_root_.map_sub,_root_.map_one,_root_.map_mul,_root_.map_ofNat,
    _root_.map_pow,map_H h.unit]
  exact prime_seed hc hx'

theorem main_step (hn : IsNilpotent (p:R)) (hx : φ X ^ p = 0) (hq : (p:R)*(p*u*v) = 0)
    (m : ℕ) : reversed (φ ∘ P) (φ X) p m u v = -3*(p*u*v:R)*φ X^(p-1) :=
  principal (profile ⟨p,hx⟩) hn hx hq (seed hx) m

end Leading
