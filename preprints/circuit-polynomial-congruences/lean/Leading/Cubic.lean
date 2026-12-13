import Leading.Ternary
/-! The three-power terms survive one degree later. -/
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

lemma start4 (h : Profile x F) :
    F 4 = H F 4 0 * (H F 3 0)^4 := by
  obtain ⟨h₁,h₂,_⟩ := third_units h
  have he := H_expand h.unit 0 0 4
  change F 4 = newton F 0 0 4 * F 0 at he
  rw [he,h.start 0 (by decide)]
  norm_num [newton,prod_range_succ,Nat.choose,h₁,h₂]
  ring

lemma start5 (h : Profile x F) :
    F 5 = H F 5 0 * ((H F 4 0)^5 * (H F 3 0)^10) := by
  obtain ⟨h₁,h₂,_⟩ := third_units h
  have he := H_expand h.unit 0 0 5
  change F 5 = newton F 0 0 5 * F 0 at he
  rw [he,h.start 0 (by decide)]
  norm_num [newton,prod_range_succ,Nat.choose,h₁,h₂]
  ring

lemma third_one (hc : (3:R)=0) (x : R) : (1+x)^3=1+x^3 := by
  linear_combination (x+x^2)*hc

lemma cube_near (hc : (3:R)=0) (hx : x^4=0) (h : x^2 ∣ a-1) : a^3=1 := by
  have h₀ : ((3:ℕ):R)=0 := by simpa using hc
  apply kill_pow (zero_nil h₀) _ h h₀
  rw [← pow_mul]
  exact pow_eq_zero_of_le (by decide) hx

lemma H3 (h : Profile x F) (h3 : F 3 = 1 + x) : H F 3 0 = 1+x :=
  (third_units h).2.2.trans h3

lemma H4 (h : Profile x F) (hc : (3:R)=0) (hx : x^4=0)
    (h3 : F 3 = 1 + x) (h4 : F 4 = 1+x+x^2+x^3) :
    H F 4 0 = 1 + x^2 - x^3 := by
  apply ((h.units 3 0).pow 4).mul_right_cancel
  rw [← start4 h,H3 h h3,h4,pow_succ (1+x) 3,third_one hc]
  linear_combination (-x+x^3)*hx

lemma H5 (h : Profile x F) (hc : (3:R)=0) (hx : x^4=0)
    (h3 : F 3 = 1 + x) (h4 : F 4 = 1+x+x^2+x^3) (h5 : F 5 = 1+x+2*x^2+x^3) :
    H F 5 0 = 1 + x^3 := by
  have ha := cube_near hc hx (h.order 4 0)
  have hb : (1+x)^9 = 1 := by
    rw [show 9 = 3*3 by decide,pow_mul,third_one hc]
    apply cube_near hc hx
    rw [add_sub_cancel_left]
    exact pow_dvd_pow x (by decide)
  apply (((h.units 4 0).pow 5).mul ((h.units 3 0).pow 10)).mul_right_cancel
  rw [← start5 h,h5,show (5:ℕ)=3+2 by decide,pow_add,ha,one_mul,H4 h hc hx h3 h4,
    H3 h h3,pow_succ (1+x) 9,hb,one_mul]
  linear_combination (-x + x^2 + x^4 + x^5 - x^6)*hx

lemma fourth (h : Profile x F) (hx : x^4=0)
    (h4 : H F 4 0 = 1 + x^2 - x^3) (h5 : H F 5 0 = 1 + x^3) (m : ℕ) :
    H F 4 m = 1+x^2+((m:R)-1)*x^3 := by
  induction m with
  | zero => simp [h4,sub_eq_add_neg]
  | succ m ih =>
    rw [H_step h.unit,h.constant hx (by decide : 4+1 ≤ 4+1),h5,ih,Nat.cast_succ]
    linear_combination (x+((m:R)-1)*x^2)*hx

lemma third_cubed (h : Profile x F) (hc : (3:R)=0) (hx : x^4=0)
    (h3 : F 3 = 1+x) (m : ℕ) : (H F 3 m)^3 = 1+x^3 := by
  induction m with
  | zero => rw [H3 h h3,third_one hc]
  | succ m ih =>
    rw [H_step h.unit,mul_pow,cube_near hc hx (h.order 4 m),one_mul,ih]

lemma second_cubed (h : Profile x F) (hc : (3:R)=0) (hx : x^4=0)
    (h3 : F 3 = 1+x) (m : ℕ) : (H F 2 m)^3 = 1+(m:R)*x^3 := by
  induction m with
  | zero => rw [(third_units h).2.1,one_pow,Nat.cast_zero,zero_mul,add_zero]
  | succ m ih =>
    rw [H_step h.unit,mul_pow,third_cubed h hc hx h3,ih,Nat.cast_succ]
    linear_combination (m:R)*x^2*hx

end Leading
