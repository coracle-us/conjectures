import Leading.TernaryPowers
/-! Assemble the exceptional digit under nilpotence assumptions. -/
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

lemma merge_high (hx : x^4=0) (ha : x^2 ∣ a) (hb : x^2 ∣ b) :
    (1+a)*(1+b)=1+(a+b) := by
  have hh := mul_dvd_mul ha hb
  rw [← pow_add,hx,zero_dvd_iff] at hh
  linear_combination hh

lemma tidy (hx : x^4 = 0) {z : R} (hz : 3*z=0) (m : R) :
    (1+z*m*x^3)*((1+z*x^3)*(1+z*x^3)) *
    ((1+z*(x^2+(m-1)*x^3))*(1+z*(x^2+(m-1)*x^3))) *
      ((1+z*x^3)*(1+z*x^3)) = 1-z*x^2-z*x^3 := by
  have h₀ : x^2 ∣ z*x^3 := dvd_mul_of_dvd_right (pow_dvd_pow x (by decide)) _
  have h₁ : x^2 ∣ z*m*x^3 := dvd_mul_of_dvd_right (pow_dvd_pow x (by decide)) _
  have h₂ : x^2 ∣ z*(x^2+(m-1)*x^3) :=
    dvd_mul_of_dvd_right (dvd_add dvd_rfl (dvd_mul_of_dvd_right (pow_dvd_pow x (by decide)) _)) _
  rw [merge_high hx h₀ h₀,merge_high hx h₂ h₂,merge_high hx h₁ (dvd_add h₀ h₀),
    merge_high hx (dvd_add h₁ (dvd_add h₀ h₀)) (dvd_add h₂ h₂),
    merge_high hx (dvd_add (dvd_add h₁ (dvd_add h₀ h₀)) (dvd_add h₂ h₂)) (dvd_add h₀ h₀)]
  linear_combination (x^2+(m+1)*x^3)*hz

lemma quad_three (hn : IsNilpotent (3:R)) (hx : φ X^4=0) (hq : 3*(3*(u:R)*v)=0) (m : ℕ) :
    quad (φ ∘ P) m (3*u) (3*v) = 1 - 3*(u:R)*v*φ X^2 - 3*(u:R)*v*φ X^3 := by
  let F := φ ∘ P
  have h := profile (φ:=φ) ⟨4,hx⟩
  have ht : 3*(3*(v:R)*u)=0 := by rwa [mul_right_comm (3:R) (v:R)]
  have et : 3*(v:R)*u=3*(u:R)*v := mul_right_comm ..
  have h₅ : φ X^2 ∣ H F 5 m - 1 := (pow_dvd_pow _ (by decide : 2 ≤ 5-2)).trans (h.order _ _)
  have h₂ : H F 2 m ^ (3*u*(3*v))=1 + 3*(u:R)*v*((H F 2 m)^3-1) := by
    rw [show 3*u*(3*v)=3*(3*u*v) by ring,pow_third hn hx (h.near 2 m) (by
      push_cast;exact hq)]
    push_cast
    rfl
  have h₄ := power4 hx (h.order 4 m)
  have h₆ := power4 hx h₅
  obtain ⟨e₂,e₃,e₄,e₅⟩ := cubic_inputs hx hq m
  change quad F _ _ _ = _
  rw [quad3_prod h hx,h₂,power3 hn hx (h.near 3 m) hq,power3 hn hx (h.near 3 m) ht]
  simp only [F] at *
  simp only [h₄,h₆,Nat.cast_mul,Nat.cast_ofNat,choose_three_3 hq,choose_three_3 ht,
    choose_four_3 hn hq,choose_four_3 hn ht,choose_two_two hn hq,choose_mix_3 hn hq,
    choose_mix_3 hn ht,et,e₂,e₃,e₄,e₅,zero_mul,add_zero,mul_one,one_mul]
  exact tidy hx hq (m:R)

theorem main_three (hn : IsNilpotent (3:R)) (hx : φ X ^ 4 = 0)
    (hq : 3*(3*(u:R)*v) = 0) (m : ℕ) :
    reversed (φ ∘ P) (φ X) 3 m u v = -(3*(u:R)*v)*φ X^3 := by
  have h := profile (φ:=φ) ⟨4,hx⟩
  have hw : φ X^2 ∣ (1-φ X^(3-1))-1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr dvd_rfl
  rw [reversed,Nat.mul_add,quad_clear h.unit,quad_three hn hx hq,power4 hx hw]
  have he := close_prod (h.close (m+3*u)) (h.close (m+3*v))
  obtain ⟨y,hy⟩ := he
  rw [eq_add_of_sub_eq hy]
  norm_num
  linear_combination -3*(u:R)*v*y*hx

end Leading
