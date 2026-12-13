import Cube.Block
/-! The two-term answer in dimension three and the upper terms in dimensions four and five. -/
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

lemma half (hc : (p:R)=0) (ho : 2 < p) : (2:R)*(((p-1)/2 : ℕ):R) = -1 := by
  have he := congrArg (fun n : ℕ => (n:R)) (twice ho)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp.out.pos,hc,zero_sub,Nat.cast_one] at he
  exact he

lemma second_input (hc : (p:R)=0) (hp₅ : 5 ≤ p) (hr : φ X^(2*p-1)=0) (n : ℕ) :
    H (Cumulants.mDiff p (φ ∘ P)) 2 n = 1-φ X^p+3*φ X^(2*p-2) := by
  have ho : 2 < p := by omega
  have ht : IsNilpotent (φ X^(p-2)) := by
    refine ⟨3,?_⟩
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega) hr
  have h₃ : (φ X^(p-2))^3*φ X=0 := by
    rw [← pow_mul,← pow_succ]
    exact pow_eq_zero_of_le (by omega) hr
  have h₂ : (φ X^(p-2))^2*φ X^3=0 := by
    rw [← pow_mul,← pow_add,show (p-2)*2+3=2*p-1 by omega,hr]
  rw [eliminate hc ho ⟨_,hr⟩ h₃ (Or.inl rfl) h₂,block_two ht h₃ h₂,
    ← pow_mul,← pow_add,← pow_add,show p-2+2=p by omega,show (p-2)*2+2=2*p-2 by omega]
  have hs : (1+2*φ X^p-6*φ X^(2*p-2)-1)^2=0 := by
    have hd : φ X^p ∣ 1+2*φ X^p-6*φ X^(2*p-2)-1 := by
      rw [sub_right_comm,add_sub_cancel_left]
      exact dvd_sub (dvd_mul_left ..) (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    have h := pow_dvd_pow_of_dvd hd 2
    rwa [← pow_mul,pow_eq_zero_of_le (by omega : 2*p-1 ≤ p*2) hr,zero_dvd_iff] at h
  rw [pow_sq hs]
  linear_combination (φ X^p-3*φ X^(2*p-2))*half hc ho

lemma wide (hc : (p:R)=0) (ho : 2 < p) {d : ℕ} (hd : 1 ≤ d) (hr : x^(d+1)=0) :
    (1-12*x^d)^((p-1)/2)=1+6*x^d := by
  have h := squared hr hd (-12) ((p-1)/2)
  norm_num at h
  linear_combination h - 6*x^d*half hc ho

lemma third_input (hc : (p:R)=0) (hp₅ : 5 ≤ p) (hr : φ X^(2*p)=0) (n : ℕ) :
    H (Cumulants.mDiff p (φ ∘ P)) 3 n = 1+6*φ X^(2*p-1) := by
  have ho : 2 < p := by omega
  have ht : IsNilpotent (φ X^(p-2)) := by
    refine ⟨4,?_⟩
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega) hr
  have h₃ : (φ X^(p-2))^3*φ X=0 := by
    rw [← pow_mul,← pow_succ]
    exact pow_eq_zero_of_le (by omega) hr
  have h₂ : (φ X^(p-2))^2*φ X^4=0 := by
    rw [← pow_mul,← pow_add,show (p-2)*2+4=2*p by omega,hr]
  rw [eliminate hc ho ⟨_,hr⟩ h₃ (Or.inr (Or.inl rfl)) h₂,block_three ht h₃ h₂,
    ← pow_mul,← pow_add,show (p-2)*2+3=2*p-1 by omega]
  exact wide hc ho (by omega) (by rwa [Nat.sub_add_cancel (by omega)])

lemma fourth_input (hc : (p:R)=0) (hp₇ : 7 ≤ p) (hr : φ X^(2*p+1)=0) (n : ℕ) :
    H (Cumulants.mDiff p (φ ∘ P)) 4 n = 1+6*φ X^(2*p) := by
  have ho : 2 < p := by omega
  have ht : IsNilpotent (φ X^(p-2)) := by
    refine ⟨4,?_⟩
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega) hr
  have h₃ : (φ X^(p-2))^3*φ X=0 := by
    rw [← pow_mul,← pow_succ]
    exact pow_eq_zero_of_le (by omega) hr
  have h₂ : (φ X^(p-2))^2*φ X^5=0 := by
    rw [← pow_mul,← pow_add,show (p-2)*2+5=2*p+1 by omega,hr]
  rw [eliminate hc ho ⟨_,hr⟩ h₃ (Or.inr (Or.inr rfl)) h₂,block_four ht h₃,
    ← pow_mul,← pow_add,show (p-2)*2+4=2*p by omega]
  exact wide hc ho (by omega) hr

end Cube

