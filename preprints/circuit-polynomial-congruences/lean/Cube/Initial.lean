import Cube.Action
/-! Reduction of the full operator to two constant sequences. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {f : ℕ → M} {g : ℕ → N} {a b : ℤ[X]}

lemma act_above {v : M} (h : act (X^k*a) f = fun _ => v) (hj : k < j) :
    act (X^j*a) f=0 := by
  have he : act (X^(k+1)) (act a f)=0 := by
    rw [act_power,← act_mul (X^k) a,h,act_X_const]
  rw [act_mul]
  exact act_kill he (pow_dvd_pow _ hj)

namespace PrimeData
variable (d : PrimeData p)

lemma slope (k : ℕ) : X^(k+1) ∣ d.W^k-X^k := by
  obtain ⟨z,hz⟩ := d.first
  have ht : X ∣ ((X*z+1)^k-1) := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp
  rw [show d.W=X*(X*z+1) by rw [eq_add_of_sub_eq hz];ring,
    mul_pow,show X^k*(X*z+1)^k-X^k=X^k*((X*z+1)^k-1) by ring,pow_succ]
  exact mul_dvd_mul_left _ ht

lemma leading {v : M} (h : act (X^k*a) f = fun _ => v) :
    act (d.W^k*a) f = fun _ => v := by
  have he := act_above h (Nat.lt_succ_self _)
  rw [← h]
  apply act_congr he
  rw [← sub_mul]
  exact mul_dvd_mul_right (d.slope k) _

lemma higher {v : M} (h : act (X^k*a) f = fun _ => v) (hj : k < j) :
    act (d.W^j*a) f=0 := by
  apply act_kill (act_above h hj)
  exact mul_dvd_mul_right (pow_dvd_pow_of_dvd d.low _) _

lemma coeff_form (j : ℕ) : d.J j =
    C (↑(j+1):ℤ)*(d.W^j*A p) - C (j:ℤ)*(d.W^(j+1)*C (p:ℤ)) := by
  rw [d.static,pow_succ]
  ring

variable {u v : M}

lemma head (h : act (X^k*A p) f = fun _ => u)
    (h' : act (X^(k+1)*C (p:ℤ)) f = fun _ => v) :
    act (d.J k) f = fun _ => (k+1) • u - k • v := by
  rw [d.coeff_form,act_sub,act_mul,act_mul (C (k:ℤ)) _,act_C,act_C,d.leading h,
    d.leading h',natCast_zsmul,natCast_zsmul]
  rfl

lemma tail (h : act (X^k*A p) f = fun _ => u)
    (h' : act (X^(k+1)*C (p:ℤ)) f = fun _ => v) (hj : k < j) :
    act (d.J j) f = 0 := by
  rw [d.coeff_form,act_sub,act_mul,act_mul (C (j:ℤ)) _,act_C,act_C,d.higher h hj,
    d.higher h' (Nat.succ_lt_succ hj),smul_zero,smul_zero,sub_zero]

end PrimeData
end Cube
