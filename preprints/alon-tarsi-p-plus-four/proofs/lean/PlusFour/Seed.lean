import PlusFour.Gaussian

/-!
# A single scalar series

We will clear at most six factors of den in reducing the ordinary
exponents. Set core = J(0) / den^6. Two first-order equations suffice
to evaluate the diagonal coefficients of core.
-/
noncomputable section
set_option autoImplicit false
namespace PlusFour
open MvPowerSeries

@[simp] lemma down_zero (p : Var) : down p 0 = 0 := by simp [down]

@[simp] lemma down_unit (p q : Var) :
    down p (unitE q) = if p = q then J 0 else 0 := by
  by_cases h : p = q
  · subst q
    simp [down]
  · simp [down,h]

lemma pairYZ (a : Fin 7) (ha : a ≠ 0) :
    den * J (Y a + Z a) = lin * J 0 := by
  rw [J_Z _ a ha]
  simp [Y,left,right]

lemma pairYY (a : Fin 7) (ha : a ≠ 0) :
    den * J (Y (mate a) + Y a) = R * (phase a:Jet) * J 0 := by
  rw [J_Y _ a ha]
  simp [Y,left,right]

lemma pairZZ (a : Fin 7) (ha : a ≠ 0) :
    den * J (Z (mate a) + Z a) = -(S * (phase a:Jet) * J 0) := by
  rw [J_Z _ a ha]
  simp [Z,left,right]

lemma dt_origin : den * pderiv 0 (J 0) = (-24*den + 12*lin) * J 0 := by
  rw [J_t]
  simp only [H₀,liftJ,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat]
  linear_combination 2 * pairYZ 1 (by decide) + 2 * pairYZ 2 (by decide)
    + 2 * pairYZ 3 (by decide) + 2 * pairYZ 4 (by decide)
    + 2 * pairYZ 5 (by decide) + 2 * pairYZ 6 (by decide)

lemma ds_origin : den * pderiv 1 (J 0) = (6*den - 3)*R * J 0 := by
  rw [J_s]
  have hx := J_x 0
  have h₁ := pairYY 2 (by decide)
  have h₂ := pairYY 4 (by decide)
  have h₃ := pairYY 6 (by decide)
  simp [phase,mate] at h₁ h₂ h₃
  simp only [A,liftJ,zero_add,add_zero,Int.cast_neg,Int.cast_ofNat,Int.cast_one,one_mul,
    down_zero] at hx ⊢
  linear_combination 6*den*hx - h₁ + h₂ - h₃

lemma dr_origin : den * pderiv 2 (J 0) = (6*den - 3)*S * J 0 := by
  rw [J_r]
  have hx := J_z 0
  have h₁ := pairZZ 2 (by decide)
  have h₂ := pairZZ 4 (by decide)
  have h₃ := pairZZ 6 (by decide)
  simp [phase,mate] at h₁ h₂ h₃
  simp only [E,liftJ,zero_add,add_zero,Int.cast_neg,Int.cast_one,one_mul,
    down_zero] at hx ⊢
  linear_combination den*hx + h₁ - h₂ + h₃

@[simp] lemma constant_den : constantCoeff den = 1 := by
  simp [den,lin,T,S,R,constantCoeff_X]

theorem den_unit : IsUnit den :=
  isUnit_iff_constantCoeff.mpr (by simp)

def core : Jet := (den⁻¹)^6 * J 0

lemma clear_core : den^6 * core = J 0 := by
  rw [core, ← mul_assoc, ← mul_pow, MvPowerSeries.mul_inv_cancel den (by simp), one_pow, one_mul]

theorem core_start : raw 0 0 0 core = 1 := by
  have h := congrArg (fun f => raw 0 0 0 f) clear_core
  change raw 0 0 0 (den^6 * core) = raw 0 0 0 (J 0) at h
  rw [J_raw] at h
  have h0 : moment 0 0 0 0 = 1 := by
    simp only [moment,pow_zero,one_mul,Module.End.one_apply]
    decide +kernel
  simpa [h0] using h

lemma core_diff (v : Fin 3) (a : Jet) (ha : den * pderiv v (J 0) = a * J 0) :
    den * pderiv v core = (a - 6 * pderiv v den) * core := by
  rw [← clear_core,Derivation.leibniz,pderiv_pow,smul_eq_mul,smul_eq_mul] at ha
  norm_num at ha
  apply (den_unit.pow 6).mul_right_cancel
  linear_combination ha

lemma diff_two (v : Fin 3) : pderiv v (2:Jet) = 0 := by
  rw [show (2:Jet) = 1+1 by norm_num,map_add,pderiv_one,zero_add]

theorem core_dt : den * pderiv 0 core = (-24*den + 36*lin) * core := by
  rw [core_diff _ _ dt_origin]
  have he : pderiv 0 den = -4 * lin := by
    simp [den,lin,T,S,R,Derivation.leibniz,smul_eq_mul,
      diff_two,pderiv_X_of_ne (show (1:Fin 3) ≠ 0 by decide),
      pderiv_X_of_ne (show (2:Fin 3) ≠ 0 by decide)]
    ring
  rw [he]
  ring

theorem core_ds : den * pderiv 1 core = (6*den-9) * R * core := by
  rw [core_diff _ _ ds_origin]
  have he : pderiv 1 den = R := by
    simp [den,lin,T,S,R,Derivation.leibniz,smul_eq_mul,
      diff_two,pderiv_X_of_ne (show (0:Fin 3) ≠ 1 by decide),
      pderiv_X_of_ne (show (2:Fin 3) ≠ 1 by decide)]
  rw [he]
  ring

end PlusFour
