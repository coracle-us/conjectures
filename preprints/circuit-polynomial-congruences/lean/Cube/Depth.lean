import Cube.PrimeInputs
/-! Computing the input tests, including the delay at eleven. -/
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

variable {t c y w : R} {e : ℕ → R}

variable [hp : Fact p.Prime]

lemma cube_digit : Digit p 2 p (-11) := by
  have hp₂ := hp.out.two_le
  intro T _ ψ ht hx
  by_cases hp₅ : 5 ≤ p
  · refine digit2 (p:=p) ?_ ψ ht hx
    intro R _ φ hc hr n
    rw [← drop_ratio hc ⟨_,hr⟩ (by decide : 2 ≤ 2),second_input hc hp₅ (pow_eq_zero_of_le (by omega) hr),pow_eq_zero_of_le
      (by omega : p+1 ≤ 2*p-2) hr,mul_zero,add_zero]
  have hp₄ : p ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hp.out
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
  · exact binary ψ ht hx
  · exact ternary ψ ht hx

lemma combined (ha : a^2=0) (hab : a*b=0) (hb : b^2=0) :
    (1-a+3*b)^3=(1-11*a+9*b)*(1+4*a)^2 := by
  linear_combination (75+175*a-135*b)*ha - 90*hab + (27-27*a+27*b)*hb

lemma eleven : Digit 11 2 20 9 := by
  intro R _ φ hc hr
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨1-φ X^11+3*φ X^20,1+4*φ X^11,second_input hc (by decide) hr,
    H3_fp hc (pow_eq_zero_of_le (by decide) hr),?_⟩
  have h₀ : (φ X^11)^2=0 := by rw [← pow_mul];exact pow_eq_zero_of_le (by decide) hr
  have h₁ : φ X^11*φ X^20=0 := by rw [← pow_add];exact pow_eq_zero_of_le (by decide) hr
  have h₂ : (φ X^20)^2=0 := by rw [← pow_mul];exact pow_eq_zero_of_le (by decide) hr
  norm_num at hc ⊢
  rw [combined h₀ h₁ h₂,hc,zero_mul,sub_zero]

lemma four_digit (hp₅ : 5 ≤ p) : Digit p 3 (2*p-1) 24 := by
  intro R _ φ hc hr
  have h := hr
  rw [Nat.sub_add_cancel (by omega)] at h
  refine ⟨1+6*φ X^(2*p-1),1,third_input hc hp₅ h,high_fp hc ⟨_,hr⟩ (k:=4) h,?_⟩
  have hh := squared hr (by omega) 6 4
  norm_num at hh ⊢
  exact hh

lemma five_digit (hp₇ : 7 ≤ p) : Digit p 4 (2*p) 30 := by
  intro R _ φ hc hr
  refine ⟨1+6*φ X^(2*p),1,fourth_input hc hp₇ hr,high_fp hc ⟨_,hr⟩
    (k:=5) (pow_eq_zero_of_le (by omega) hr),?_⟩
  have hh := squared hr (by omega) 6 5
  norm_num at hh ⊢
  exact hh

end Cube
