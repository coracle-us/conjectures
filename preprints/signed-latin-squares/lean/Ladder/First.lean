import Ladder.Back
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
open MvPolynomial AlonTarsiConstants
open scoped Nat
variable {K R J : Type} [Field K] [CommRing R] [CommRing J]
variable {A B : Grid m} {S T : Rates m}
variable {c : ℤ} {D : Ex m}

def rowWeight (A : Grid m) := ∑ i, ∑ j, if i.val=0 then A i j else 0

lemma val_scale (x : K) (A : Grid m) :
    value (act (scale m x) (vars m K) 1) A =
      (C x)^rowWeight A * value (vars m K) A := by
  simp only [value,scale_entry,mul_pow,prod_mul_distrib]
  unfold rowWeight
  apply congrArg (· * _)
  rw [←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  split <;> simp

lemma flag_scale (x : K) (T : Rates m) :
    flag (act (scale m x) (vars m K) 1) T =
      (C x)^slots T * flag (vars m K) T := by
  simp only [slots,flag,head_scale,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

lemma charge [Infinite K] (h : ∀ D : Ex m, c ∣ Rect.signed r D) (hc : c ≠ 0)
    (hm : 0 < m) (A : Grid m) (T : Rates m)
    (hf : signal K m r c (value (vars m K) A * flag (vars m K) T) ≠ 0) : slots T ≤ r := by
  have he (x : K) : x^(rowWeight A + slots T) = x^r := by
    have hd : (scale m x).det = x := by rw [scale,det_diagonal,first_prod hm]
    have hg := signal_change h hc (scale m x) 1 (value (vars m K) A * flag (vars m K) T)
    rw [map_mul,change_value,change_flag,val_scale,flag_scale,hd,det_one,mul_one,
      mul_mul_mul_comm,←pow_add,←map_pow,←smul_eq_C_mul,map_smul,smul_eq_mul] at hg
    exact mul_right_cancel₀ hf hg
  have hh : (Polynomial.X : Polynomial K) ^ (rowWeight A + slots T) =
      Polynomial.X ^ r := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,he]
  have ha := congrArg Polynomial.natDegree hh
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow] at ha
  omega
end Ladder
