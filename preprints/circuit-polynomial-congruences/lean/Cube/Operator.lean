import Leading.Result
/-! Initial form of an arbitrary power of the p-shift. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}

def A (p : ℕ) : ℤ[X] := (X+1)^p-1

structure PrimeData (p : ℕ) where
  W : ℤ[X]
  eqn : A p = C (p:ℤ) * W + X^p
  first : X^2 ∣ W-X

def data (p : ℕ) [hp : Fact p.Prime] : PrimeData p := by
  have hd : C (p:ℤ) ∣ A p - X^p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [A,coeff_sub,coeff_sub,coeff_X_add_one_pow,coeff_one,coeff_X_pow]
    rcases eq_or_ne i 0 with rfl|hn
    · simp [hp.out.ne_zero.symm]
    rcases lt_trichotomy i p with h|h|h
    · simp only [ite_eq_right hn,ite_eq_right h.ne,sub_zero]
      exact Int.natCast_dvd_natCast.mpr (hp.out.dvd_choose_self hn h)
    · simp [h,hp.out.ne_zero]
    · simp [hn,h.ne',Nat.choose_eq_zero_of_lt h]
  let W := Classical.choose hd
  have he : A p - X^p = C (p:ℤ) * W := Classical.choose_spec hd
  refine ⟨W,eq_add_of_sub_eq he,?_⟩
  rw [X_pow_dvd_iff]
  intro i hi
  have h := congrArg (fun f : ℤ[X] => f.coeff i) he
  simp only [A,coeff_sub,coeff_X_add_one_pow,coeff_one,coeff_X_pow,coeff_C_mul] at h
  rw [coeff_sub,coeff_X,sub_eq_zero]
  apply mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.out.ne_zero)
  rw [← h]
  have h₀ := hp.out.one_lt
  interval_cases i <;> simp [hp.out.ne_zero.symm,h₀.ne]

namespace PrimeData
variable (d : PrimeData p)

lemma low : X ∣ d.W := by
  have hh := (dvd_pow_self (X:ℤ[X]) (by decide : 2≠0)).trans d.first
  exact (dvd_sub_left dvd_rfl).mp hh

def J (k : ℕ) :=
  C (p:ℤ) * d.W^(k+1) + C (↑(k+1):ℤ) * d.W^k * X^p

lemma start : d.J 0 = A p := by simp [J,d.eqn]

lemma static (k : ℕ) :
    d.J k = C (↑(k+1):ℤ)*d.W^k*A p - C (k:ℤ)*d.W^k*(C (p:ℤ)*d.W) := by
  rw [J,d.eqn,Nat.cast_add,Nat.cast_one,_root_.map_add,_root_.map_one,pow_succ]
  ring

lemma reduce (k : ℕ) :
    A p * d.J k - C (p:ℤ) * d.J (k+1) = C (↑(k+1):ℤ)*d.W^k*X^(2*p) := by
  rw [d.eqn,J,J,pow_add,show (k+1+1:ℕ)=(k+1)+1 from rfl]
  simp only [Nat.cast_add,Nat.cast_one,_root_.map_add,_root_.map_one]
  rw [pow_succ d.W (k+1),pow_succ d.W k,two_mul,pow_add]
  ring

lemma powers (k : ℕ) :
    X^(2*p+k) ∣ (A p)^(k+2) - C (p:ℤ)^(k+1)*d.J (k+1) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,zero_add,zero_add,pow_one,show (A p)^2=A p*d.J 0 by rw [d.start,pow_two],d.reduce]
    exact dvd_mul_left _ _
  | succ k ih =>
    have ha : X ∣ A p := by rw [X_dvd_iff,A,coeff_zero_eq_eval_zero];simp
    have h₁ := mul_dvd_mul ih ha
    rw [← pow_succ] at h₁
    have h₂ : X^(2*p+k.succ) ∣ C (p:ℤ)^(k+1) * (A p * d.J (k+1)-C (p:ℤ)*d.J (k+2)) := by
      rw [d.reduce,add_comm (2*p),pow_add]
      exact dvd_mul_of_dvd_right (mul_dvd_mul
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d.low _) _) dvd_rfl) _
    convert dvd_add h₁ h₂ using 1
    rw [show k.succ+2=k+2+1 by omega,pow_succ (A p) (k+2),pow_succ (C (p:ℤ)) (k+1)]
    ring

end PrimeData
end Cube
