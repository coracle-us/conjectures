import Leading.Lift
/-! The exceptional prime. Determine the first three input polynomials modulo 3. -/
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

lemma order_three : circuitPolyStar 3 = X^3+4*X^2+3*X := by
  have hd := bounded 3
  have h₀ := circuitPolyStar_eval_neg_eq_zero (a:=0) (n:=3) (by decide)
  have h₁ := circuitPolyStar_eval_neg_eq_zero (a:=1) (n:=3) (by decide)
  have h₂ := circuitPolyStar_eval_one 3
  have h₃ := (X_dvd_iff.mp (head_one 3))
  rw [coeff_sub,P,coeff_reflect,revAt_le (by decide),Nat.sub_zero,coeff_one_zero,
    sub_eq_zero,show Nat.choose 3 2=3 by decide] at h₃
  have hc := (circuitPolyStar 3).as_sum_range_C_mul_X_pow'
    (n:=4) (hd.trans_lt (by decide))
  simp only [sum_range_succ,sum_range_zero,zero_add,h₃] at hc
  rw [coeff_zero_eq_eval_zero,show (circuitPolyStar 3).eval 0=0 by simpa using h₀] at hc
  rw [hc] at h₁ h₂ ⊢
  norm_num [Nat.factorial] at h₁ h₂
  have ha : (circuitPolyStar 3).coeff 1 = 3 := by omega
  have hb : (circuitPolyStar 3).coeff 2 = 4 := by omega
  rw [ha,hb]
  norm_num
  ring

lemma third_small :
    Connected.red 3 (circuitPolyStar 3) = Connected.red 3 (X^3+X^2) := by
  rw [← sub_eq_zero,← _root_.map_sub,Connected.red_prime,order_three]
  refine ⟨X^2+X,?_⟩
  norm_num
  ring

lemma third_translate (hc : (3:R)=0) (c : ℕ) :
    φ (reflect (3:ℕ) ((circuitPolyStar 3).comp (X+(c:ℤ[X])))) =
      (1+(c:R)*φ X)^3 + φ X*(1+(c:R)*φ X)^2 := by
  have h₀ : ((3:ℕ):R)=0 := by simpa using hc
  rw [prime_eval h₀ (prime_translate third_small _),add_comp,pow_comp,pow_comp,X_comp,
    reflect_add,reflect_shift c (by decide),reflect_shift c (by decide)]
  norm_num

lemma P3 (hc : (3:R)=0) : φ (P 3) = 1 + φ X := by
  simpa [P,show Nat.choose 3 2=3 by decide] using third_translate (φ:=φ) hc 0

lemma P4 (hc : (3:R)=0) (hx : φ X ^ 4 = 0) : φ (P 4) = 1 + φ X + φ X^2 + φ X^3 := by
  have h₀ : ((3:ℕ):R)=0 := by simpa using hc
  rw [P_shift h₀ 1,show Nat.choose 3 2=3 by decide,third_translate hc,tiny (by decide)]
  norm_num
  linear_combination (φ X^2 + φ X - φ X^3)*hc + (-5 - 2*φ X)*hx

lemma P5 (hc : (3:R)=0) (hx : φ X ^ 4 = 0) :
    φ (P 5) = 1 + φ X + 2*φ X^2 + φ X^3 := by
  have h₀ : ((3:ℕ):R)=0 := by simpa using hc
  rw [P_shift h₀ 2,show Nat.choose 3 2=3 by decide,third_translate hc,tiny (by decide)]
  norm_num
  linear_combination (2*φ X + 4*φ X^2 - φ X^3)*hc +
    (-31 - 17*φ X + 16*φ X^2 + 12*φ X^3)*hx

lemma third_units (h : Profile x F) :
    H F 1 0 = 1 ∧ H F 2 0 = 1 ∧ H F 3 0 = F 3 := by
  have hh := h.start
  norm_num [H,mDiff,hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)]

end Leading
