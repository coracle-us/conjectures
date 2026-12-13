import Positive.Colors
import Rotation.Multiplicity

/-! A positive analogue to the estimate for the signed colours. -/
set_option autoImplicit false
noncomputable section
namespace Positive
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph Rotation
open scoped Nat

variable {n : ℕ}
lemma positive_mark (p a u : ℕ) (hp : 0 < p) (E : Finset (StarArc n)) :
    (∏ v, fee p (a*(p-1)) u E v) ∣ ((derivative^[u] (subStar n E).circuitPoly).eval (a:ℤ)) := by
  induction u generalizing E with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact color p a hp E
  | succ u ih =>
    rw [Function.iterate_succ_apply,diff_eq,iterate_derivative_sum,eval_finsetSum]
    refine Finset.dvd_sum fun F hF => ?_
    rw [iterate_derivative_C_mul,eval_mul,eval_C]
    have hc : (∏ v, (((deg (E \ F) v-1)! : ℕ):ℤ)) ∣ (eulerCircuitCount (E \ F) : ℤ) := by
      have h := euler_factor (subStar n (E \ F))
      simp only [deg_out] at h
      exact_mod_cast h
    apply dvd_trans _ (mul_dvd_mul hc (ih F))
    rw [← prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    simp only [fee,Nat.succ_mul]
    have hs := deg_sum (mem_powerset.mp hF) i
    split_ifs with h k
    · exact dvd_mul_left _ _
    · apply dvd_mul_of_dvd_left
      exact_mod_cast Nat.dvd_factorial hp (show p ≤ deg (E \ F) i-1 by omega)
    · exact one_dvd _
    · exact one_dvd _

theorem positive_derivative (p n a u : ℕ) (hp : 0 < p) (h : a*(p-1)+u*p < n-1) :
    (p:ℤ)^n ∣ (derivative^[u] (circuitPolyStar n)).eval (a:ℤ) := by
  simpa only [fee,deg_univ, h, ite_true,prod_const,card_univ,Fintype.card_fin,
    circuitPoly_subStar_univ] using positive_mark p a u hp (univ : Finset (StarArc n))


variable {p b u : ℕ} [hp : Fact p.Prime]

lemma positive_vanish (hu : u < p) (h : b*(p-1)+u*p < n-1) :
    (p:ℤ)^n ∣ (taylor (b:ℤ) (circuitPolyStar n)).coeff u := by
  rw [taylor_coeff]
  have hd := positive_derivative p n b u hp.out.pos h
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply,eval_smul,nsmul_eq_mul] at hd
  exact (hp.out.coprime_factorial_of_lt hu).isCoprime.pow_left.dvd_of_dvd_mul_left hd

end Positive
