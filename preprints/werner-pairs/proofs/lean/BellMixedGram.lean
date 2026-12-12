import BellValues

/-! # A weighted Gram factorization for operators exchanging the two sectors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {T : Op}

theorem exchange_other (hx : T * P = Q * T) : T * Q = P * T := by
  rw [Q,Matrix.mul_sub,Matrix.mul_one,hx,Q,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]

theorem exchange_sum (hx : T * P = Q * T) : P * T * Q + Q * T * P = T := by
  rw [Matrix.mul_assoc,exchange_other hx,← Matrix.mul_assoc,P_sq,Matrix.mul_assoc Q T,
    hx,← Matrix.mul_assoc,Q_sq,← Matrix.add_mul,Q,add_sub_cancel,Matrix.one_mul]

theorem weighted_gram (ht : Tᴴ = T) (hx : T * P = Q * T)
    {u : ℂ} (hu : 0 ≤ u) (hn : u ≠ 0) (hs : 0 ≤ 1/u) :
    (u • P + (1/u) • (Q * T^2 * Q) + T).PosSemidef := by
  have hr : star u = u := IsSelfAdjoint.of_nonneg hu
  have hp := (Matrix.posSemidef_self_mul_conjTranspose (u • P + Q * T)).smul hs
  have he : (u • P + Q*T) * (u • P + Q*T)ᴴ =
      u • (u • P) + u • T + Q * T^2 * Q := by
    rw [conjTranspose_add,conjTranspose_smul,hr,P_adj,conjTranspose_mul,Q_adj,ht,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      P_sq,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc P,← Matrix.mul_assoc _ T Q,
      Matrix.mul_assoc Q T T,← pow_two]
    have hh := congrArg (fun S : Op => u • S) (exchange_sum hx)
    rw [smul_add] at hh
    rw [← hh]
    module
  rw [he,smul_add,smul_add,smul_smul,one_div_mul_cancel hn,one_smul,smul_smul,
    one_div_mul_cancel hn,one_smul,add_right_comm] at hp
  exact hp

theorem weighted_both (ht : Tᴴ = T) (hx : T * P = Q * T) {z : ℝ} (hz : 0 < z) :
    ((2*z:ℂ) • P + (1/(2*z):ℂ) • (Q * T^2 * Q) + T).PosSemidef ∧
    ((2*z:ℂ) • P + (1/(2*z):ℂ) • (Q * T^2 * Q) - T).PosSemidef := by
  have hu : (0:ℂ) ≤ 2*z := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      real_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.le)
  have hn : (2*z:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hz.ne')
  have hs : (0:ℂ) ≤ 1/(2*z) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using
      real_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.le))
  have h₁ : (-T)ᴴ = -T := by rw [conjTranspose_neg,ht]
  have h₂ : (-T) * P = Q * (-T) := by rw [Matrix.neg_mul,hx,Matrix.mul_neg]
  refine ⟨weighted_gram ht hx hu hn hs,?_⟩
  have hm := weighted_gram h₁ h₂ hu hn hs
  rwa [neg_sq,← sub_eq_add_neg] at hm

end Bell

#print axioms Bell.exchange_other
#print axioms Bell.exchange_sum
#print axioms Bell.weighted_gram
#print axioms Bell.weighted_both
