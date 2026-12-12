import Witness

/-! # Lower bounds on cost, distance and white admixture -/
noncomputable section
namespace WBBoundary
variable {a : ℕ} {T R K D c p t l : ℝ}

def lower (a : ℕ) (D c p : ℝ) : ℝ :=
  min ((c/(2*p))^a) ((c/2)^(a+1)/(D*p^a))

theorem lower_pos (a : ℕ) (hd : 0 < D) (hc : 0 < c) (hp : 0 < p) :
    0 < lower a D c p := by unfold lower; positivity

theorem Power.mass_lower {s κ ε : ℝ} (h : Power a (D*T) R K)
    (hs : 0 ≤ s) (hr : s ≤ R) (hk : K ≤ ε * κ) :
    s^(a+1) ≤ D*κ^a * (T * ε^a) := by
  refine (pow_le_pow_left₀ hs hr _).trans (h.le.trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.defect hk _) h.scale).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem Power.rate_lower (h : Power a D R K)
    (hd : 0 < D) (hc : 0 < c) (hp : 0 < p) (ht : t ∈ Set.Icc 0 1) (_hl : 0 ≤ l)
    (hr : c*t - p*l ≤ R) (hk : K ≤ p*l) :
    lower a D c p * t^(a+1) ≤ l^a := by
  rcases le_total (c/2*t) (p*l) with hlarge|hsmall
  · have hcut : c/(2*p)*t ≤ l := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [hlarge]
    have hpow : t^(a+1) ≤ t^a := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ht.1 _) ht.2
    have hc' : 0 ≤ c/(2*p) := by positivity
    refine (mul_le_mul (min_le_left _ _) hpow (pow_nonneg ht.1 _) (pow_nonneg hc' a)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc' ht.1) hcut _
  have hr' : c/2*t ≤ R := by linarith only [hr,hsmall]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg ht.1 _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) ht.1) hr' _).trans (h.le.trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.defect hk _) hd.le).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

def exponent (a : ℕ) : ℝ := 1 + (a:ℝ)⁻¹

theorem rate_pow (ha : 0 < a) (ht : 0 ≤ t) :
    (t ^ exponent a) ^ a = t ^ (a+1) := by
  rw [← Real.rpow_mul_natCast ht]
  unfold exponent
  rw [add_mul,one_mul,inv_mul_cancel₀ (by positivity),← Nat.cast_one (R:=ℝ),
    ← Nat.cast_add, Real.rpow_natCast]

theorem lower_root (ha : 0 < a) (ht : 0 ≤ t) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (h : c*t^(a+1) ≤ l^a) :
    c ^ (a:ℝ)⁻¹ * t ^ exponent a ≤ l := by
  apply (pow_le_pow_iff_left₀ (by positivity) hl ha.ne').mp
  rwa [mul_pow,Real.rpow_inv_natCast_pow hc ha.ne',rate_pow ha ht]

theorem upper_root (ha : 0 < a) (ht : 0 ≤ t) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (h : l^a ≤ c*t^(a+1)) :
    l ≤ c ^ (a:ℝ)⁻¹ * t ^ exponent a := by
  apply (pow_le_pow_iff_left₀ hl (by positivity) ha.ne').mp
  rwa [mul_pow,Real.rpow_inv_natCast_pow hc ha.ne',rate_pow ha ht]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {L : Readings X} {z u w : X}

def slope (L : Readings X) : ℝ :=
  1 + ‖LinearMap.toContinuousLinearMap L.R‖ + ‖LinearMap.toContinuousLinearMap L.K‖

theorem slope_pos (L : Readings X) : 0 < slope L := by unfold slope; positivity

theorem Readings.distance_lower (h : Power a (D * L.mass z) (L.R z) (L.K z))
    (hz : L.mass z = 1) (hd : 0 < D) (hc : 0 < c) (ht : t ∈ Set.Icc 0 1)
    (hr : c*t ≤ L.R u) (hk : L.K u = 0) :
    lower a D c (slope L) * t^(a+1) ≤ ‖z-u‖^a := by
  rw [hz,mul_one] at h
  apply h.rate_lower hd hc (slope_pos L) ht (norm_nonneg _)
  · have hr' : ‖L.R (z-u)‖ ≤ slope L * ‖z-u‖ :=
      (LinearMap.toContinuousLinearMap L.R).le_of_opNorm_le
        (by unfold slope; linarith [norm_nonneg (LinearMap.toContinuousLinearMap L.K)]) _
    rw [map_sub,Real.norm_eq_abs] at hr'
    linarith only [hr,(abs_le.mp hr').1]
  have hk' : ‖L.K (z-u)‖ ≤ slope L * ‖z-u‖ :=
    (LinearMap.toContinuousLinearMap L.K).le_of_opNorm_le
      (by unfold slope; linarith [norm_nonneg (LinearMap.toContinuousLinearMap L.R)]) _
  rw [map_sub,hk,sub_zero,Real.norm_eq_abs] at hk'
  exact (abs_le.mp hk').2

omit [FiniteDimensional ℝ X] in
theorem Readings.noise_lower (h : Power a (D * L.mass (mix u w l)) (L.R (mix u w l))
    (L.K (mix u w l))) (hu : L.mass u = 1) (hw : L.mass w = 1)
    (hd : 0 < D) (hc : 0 < c) (ht : t ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1)
    (hr : c*t ≤ L.R u) (hk : L.K u = 0) (hwr : 0 ≤ L.R w)
    (hp : c ≤ p) (hpk : L.K w ≤ p) :
    lower a D c p * t^(a+1) ≤ l^a := by
  have he : L.mass (mix u w l) = 1 := by
    simp only [mix,map_add,map_smul,smul_eq_mul,hu,hw]; ring
  rw [he,mul_one] at h
  apply h.rate_lower hd hc (hc.trans_le hp) ht hl.1
  · simp only [mix,map_add,map_smul,smul_eq_mul]
    have he' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl.2)
    have hct := (mul_le_of_le_one_right hc.le ht.2).trans hp
    linarith only [he',mul_le_mul_of_nonneg_left hct hl.1,mul_nonneg hl.1 hwr]
  simp only [mix,map_add,map_smul,smul_eq_mul,hk,mul_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left hpk hl.1).trans (mul_comm _ _).le

end WBBoundary
