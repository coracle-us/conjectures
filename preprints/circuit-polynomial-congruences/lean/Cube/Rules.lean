import Cube.Units
/-! Rules for multiplicative differences. -/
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

open Ring (inverse)
variable {f g : ℕ → R}

lemma H_mul (hf : ∀ m, IsUnit (f m)) (g : ℕ → R) (k m : ℕ) :
    H (fun i => f i * g i) k m = H f k m * H g k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [H,H,H,Cumulants.mDiff,Cumulants.mDiff,Cumulants.mDiff,ih,ih,
      Ring.inverse_mul (.inl (H_unit hf k _))]
    ring

lemma H_const (ha : IsUnit a) (k m : ℕ) : H (fun _ => a) (k+1) m = 1 := by
  induction k generalizing m with
  | zero =>
    change a * inverse a = 1
    exact Ring.mul_inverse_cancel _ ha
  | succ k ih =>
    rw [H,Cumulants.mDiff,ih,ih,Ring.inverse_one,mul_one]

lemma H_pow (hf : ∀ m, IsUnit (f m)) (n k m : ℕ) :
    H (fun i => f i ^ n) k m = H f k m ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    cases k with
    | zero => rfl
    | succ k => exact H_const isUnit_one k m
  | succ n ih =>
    simp only [pow_succ']
    rw [H_mul hf,ih]

lemma H_step_eq (hf : ∀ m, IsUnit (f m)) {i : ℕ}
    (h : f (i+1)=a * f i) : H f 1 i = a := by
  change f (i+1)*inverse (f i)=_
  rw [h,Ring.mul_inverse_cancel_right _ _ (hf _)]

lemma H_later (hf : ∀ m, IsUnit (f m)) (k n : ℕ)
    (h : H f k (n+1)=a * H f k n) : H f (k+1) n = a := by
  rw [H,Cumulants.mDiff,h,Ring.mul_inverse_cancel_right _ _ (H_unit hf k n)]

lemma H_geo (ha : IsUnit a) (k m : ℕ) : H (fun n => a^n) (k+2) m = 1 := by
  induction k generalizing m with
  | zero =>
    have he (n) : H (fun n => a^n) 1 n = a :=
      H_step_eq (fun n => ha.pow n) (pow_succ' a n)
    change H _ (1+1) _=_
    rw [H,Cumulants.mDiff,he,he,Ring.mul_inverse_cancel _ ha]
  | succ k ih =>
    rw [show k.succ+2=k+2+1 by omega,H,Cumulants.mDiff,ih,ih,Ring.inverse_one,mul_one]

lemma H_geom_drop (ha : IsUnit a) (h : ∀ i, f i = a^i * g i) (hk : 2 ≤ k) (m : ℕ) :
    H f k m = H g k m := by
  rw [funext h,H_mul (f:=fun n => a^n) (fun n => ha.pow _)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [H_geo ha,one_mul]

lemma H_neg (h : ∀ n, IsUnit (f n)) (m : ℕ) :
    H f 2 m * (f (m+1))^2 = f (m+2) * f m := by
  have hx := H_step h 0 m
  have hy := H_step h 0 (m+1)
  have hz := H_step h 1 m
  rw [H] at hx hy
  apply (h m).mul_right_cancel
  conv_rhs => lhs;lhs;rw [hy,hz]
  linear_combination H f 2 m * f (m+1) * f m * hx

lemma H_pair (h : ∀ n, IsUnit (f n)) (m : ℕ)
    (e : f (m+2)*f m = a * (f (m+1))^2) : H f 2 m=a := by
  apply ((h (m+1)).pow 2).mul_right_cancel
  rw [H_neg h,e]

lemma unit_near (hx : IsNilpotent x) (ha : x ∣ a-1) : IsUnit a := by
  obtain ⟨k,hk⟩ := hx
  have hv := pow_dvd_pow_of_dvd ha k
  rw [hk,zero_dvd_iff] at hv
  have h₀ : IsNilpotent (a-1) := ⟨k,hv⟩
  simpa only [sub_add_cancel] using h₀.isUnit_add_one

end Cube
