import Leading.Cubic
/-! Carry the exceptional digit back from characteristic three. -/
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
open Polynomial AlonTarsiOrders
variable {φ : ℤ[X] →+* R}

def red3 (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(3:R)} :=
  Ideal.Quotient.mk (Ideal.span {(3:R)})

lemma scalar_three {z : R} (hz : 3*z=0) {a b : R} (he : red3 R a = red3 R b) :
    z*(a-1) = z*(b-1) := by
  have h : (3:R) ∣ a-b := vanish_lift _ _ ((_root_.map_sub (red3 R) _ _).trans
    (sub_eq_zero.mpr he))
  obtain ⟨c,hc⟩ := h
  linear_combination z*hc + c*hz

lemma cubic_inputs (hx : φ X^4=0) {z : R} (hz : 3*z=0) (m : ℕ) :
    z*((H (φ ∘ P) 2 m)^3-1) = z*m*(φ X)^3 ∧
    z*((H (φ ∘ P) 3 m)^3-1) = z*(φ X)^3 ∧
    z*(H (φ ∘ P) 4 m-1) = z*((φ X)^2+((m:R)-1)*(φ X)^3) ∧
    z*(H (φ ∘ P) 5 m-1) = z*(φ X)^3 := by
  have h := profile (φ:=φ) ⟨4,hx⟩
  let ψ := red3 R
  let θ := ψ.comp φ
  have hc : 3 = ψ 0 := (_root_.map_ofNat ψ 3).symm.trans
    ((vanish_base _).trans (_root_.map_zero ψ).symm)
  rw [_root_.map_zero] at hc
  have hx' : θ X ^ 4 = 0 := by rw [show θ X=ψ (φ X) by rfl,← _root_.map_pow,hx,_root_.map_zero]
  have ht := profile (φ:=θ) ⟨4,hx'⟩
  have h3 := P3 (φ:=θ) hc
  have h4 := P4 hc hx'
  have h5 := P5 hc hx'
  have e5 := H5 ht hc hx' h3 h4 h5
  have e4 := fourth ht hx' (H4 ht hc hx' h3 h4) e5 m
  have hm (i) : red3 R (H (φ ∘ P) i m) = H (θ ∘ P) i m := map_H h.unit ψ _ _
  refine ⟨?_,?_,?_,?_⟩
  · have e := scalar_three hz (a:=(H (φ ∘ P) 2 m)^3) (b:=1+(m:R)*(φ X)^3) (by
      rw [_root_.map_pow,hm,_root_.map_add,_root_.map_one,_root_.map_mul,_root_.map_natCast,
        _root_.map_pow]
      exact second_cubed ht hc hx' h3 m)
    rwa [add_sub_cancel_left,← mul_assoc] at e
  · have e := scalar_three hz (a:=(H (φ ∘ P) 3 m)^3) (b:=1+(φ X)^3) (by
      rw [_root_.map_pow,hm,_root_.map_add,_root_.map_one,_root_.map_pow]
      exact third_cubed ht hc hx' h3 m)
    rwa [add_sub_cancel_left] at e
  · have e := scalar_three hz (a:=H (φ ∘ P) 4 m) (b:=1+((φ X)^2+((m:R)-1)*(φ X)^3)) (by
      rw [hm,← add_assoc,_root_.map_add,_root_.map_add,_root_.map_one,_root_.map_pow,
        _root_.map_mul,_root_.map_sub,_root_.map_natCast,_root_.map_one,_root_.map_pow]
      exact e4)
    rwa [add_sub_cancel_left] at e
  · have e := scalar_three hz (a:=H (φ ∘ P) 5 m) (b:=1+(φ X)^3) (by
      rw [hm,ht.constant hx' (by decide : 4+1 ≤ 5),e5,_root_.map_add,_root_.map_one,_root_.map_pow]
      rfl)
    rwa [add_sub_cancel_left] at e

lemma expand3 (ha : (a-1)^4 = 0) (n : ℕ) :
    a^n = 1 + (n:R)*(a-1)+(n.choose 2:R)*(a-1)^2+(n.choose 3:R)*(a-1)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,Nat.choose_succ_succ n 1,Nat.choose_succ_succ n 2,
      Nat.choose_one_right,Nat.cast_add,Nat.cast_add]
    linear_combination (n.choose 3:R)*ha

lemma pow_third (hn : IsNilpotent (3:R)) (hx : x^4=0) (h : x ∣ a-1)
    (hm : 3*(m:R)=0) : a^(3*m) = 1 + (m:R)*(a^3-1) := by
  have h₀ : IsNilpotent ((3:ℕ):R) := by simpa using hn
  have h₁ := short h₀ (3*m) (by decide : 1+1 < 3)
  have h₂ := long (R:=R) (p:=3) m
  rw [Nat.cast_mul,Nat.cast_ofNat,hm,zero_dvd_iff] at h₁
  rw [Nat.cast_ofNat,hm,zero_dvd_iff,sub_eq_zero] at h₂
  have hv := pow_dvd_pow_of_dvd h 4
  rw [hx,zero_dvd_iff] at hv
  rw [expand3 hv,Nat.cast_mul,Nat.cast_ofNat,hm,h₂,show ((3*m).choose 2:R)=0 from h₁]
  linear_combination (a-a^2)*hm

end Leading
