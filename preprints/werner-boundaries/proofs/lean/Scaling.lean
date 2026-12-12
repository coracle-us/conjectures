import RateUpper

/-! # Matching one-sided rates along a normalized line -/
noncomputable section
namespace WBBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : PointedCone ℝ X} {V : Submodule ℝ X} {L : Readings X}
  {B E A W u : X} {a : ℕ} {μ r M c t s z z' : ℝ}

structure Path (L : Readings X) (B E W : X) (μ s : ℝ) : Prop where
  base_mass : L.mass B = 1
  direction_mass : L.mass E = μ
  white_mass : L.mass W = 1
  base_null : L.R B = 0
  direction_signal : L.R E = s
  white_nonneg : 0 ≤ L.R W
  base_defect : L.K B = 0
  direction_defect : L.K E = 0
  nonneg : 0 ≤ μ
  positive : 0 < s

theorem Path.along (p : Path L B E W μ s) (ht : t ∈ Set.Icc 0 1) :
    L.mass (ray B E μ t) = 1 ∧ s/(1+μ)*t ≤ L.R (ray B E μ t) ∧
      L.K (ray B E μ t) = 0 := by
  have hμ := p.nonneg
  have ht0 := ht.1
  simp only [ray,map_smul,map_add,smul_eq_mul,p.base_mass,p.direction_mass,p.base_null,
    p.direction_signal,p.base_defect,p.direction_defect,zero_add,mul_zero]
  refine ⟨inv_mul_cancel₀ (by positivity),?_,trivial⟩
  rw [div_mul_eq_mul_div,inv_mul_eq_div,mul_comm s]
  exact div_le_div_of_nonneg_left (mul_nonneg ht0 p.positive.le) (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_left hμ ht.2))

theorem ray_bound (hμ : 0 ≤ μ) (ht : t ∈ Set.Icc 0 1) (B E : X) :
    ‖ray B E μ t‖ ≤ ‖B‖ + ‖E‖ := by
  have ht0 := ht.1
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))).trans ?_
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem mix_bound (hμ : 0 ≤ μ) (ht : t ∈ Set.Icc 0 1) (hz : 0 ≤ z) (B E W : X) :
    ‖mix (ray B E μ t) W z - ray B E μ t‖ ≤ z * (‖W‖ + (‖B‖+‖E‖)) := by
  have he : mix (ray B E μ t) W z - ray B E μ t = z • (W - ray B E μ t) := by
    unfold mix
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl (ray_bound hμ ht B E))) hz

theorem mix_monotone (hw : W ∈ P) (hu : mix u W z ∈ P)
    (hz : z ≤ z') (hz' : z' ≤ 1) : mix u W z' ∈ P := by
  rcases (hz.trans hz').eq_or_lt with h|h
  · have he : z' = z := by linarith
    rwa [he]
  have hd : 0 < 1-z := by linarith
  have h1 := PointedCone.smul_mem P (div_nonneg (sub_nonneg.mpr hz') hd.le) hu
  have h2 := PointedCone.smul_mem P (div_nonneg (sub_nonneg.mpr hz) hd.le) hw
  have e1 : (1-z')/(1-z)*(1-z) = 1-z' := div_mul_cancel₀ _ hd.ne'
  have e2 : (1-z')/(1-z)*z + (z'-z)/(1-z) = z' := by field_simp; ring
  have hsum := P.add_mem h1 h2
  rw [mix,smul_add,smul_smul,smul_smul,e1,add_assoc,← add_smul,e2] at hsum
  exact hsum

def Bounds (L : Readings X) (P : PointedCone ℝ X) (u W : X) (l h : ℝ) : Prop :=
  (∀ z ∈ Set.Icc (0:ℝ) 1, mix u W z ∈ P → l ≤ z) ∧
  (∀ v ∈ P, L.mass v = 1 → l ≤ ‖v-u‖) ∧
  (∃ z ∈ Set.Icc (0:ℝ) 1, mix u W z ∈ P ∧ z ≤ h)

variable [FiniteDimensional ℝ X]

theorem sharp {d : ℝ} (ha0 : 0 < a) (hd : 0 < d)
    (hp : ∀ v ∈ P, Power a (d * L.mass v) (L.R v) (L.K v))
    (p : Path L B E W μ s) (hw : W ∈ interior (P : Set X))
    (hr : 0 < r) (hb : Absorbs P B V r) (ha : Approximation P V E A a M) :
    ∃ l h δ : ℝ, 0 < l ∧ 0 < h ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc 0 δ,
      Bounds L P (ray B E μ t) W (l * t ^ exponent a) (h * t ^ exponent a) := by
  obtain ⟨c,hc,hw'⟩ := white_correction hw A
  let F := max 1 ((‖E‖+‖A‖+M)/r)
  have hF : 1 ≤ F := le_max_left _ _
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hsize : ‖E‖+‖A‖+M ≤ r*F := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (le_max_right _ _)
  let b := s/(1+μ)
  let q := max b (L.K W)
  have hb' : 0 < b := div_pos p.positive (by linarith [p.nonneg])
  have hq : 0 < q := hb'.trans_le (le_max_left _ _)
  have hn := lower_pos a hd hb' hq
  have he := lower_pos a hd hb' (slope_pos L)
  let l := min ((lower a d b q)^(a:ℝ)⁻¹) ((lower a d b (slope L))^(a:ℝ)⁻¹)
  refine ⟨l,(c^a*F)^(a:ℝ)⁻¹,1/F,by unfold l; positivity,by positivity,by positivity,?_⟩
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ht.1.le,ht.2.trans (one_div_le_one_div_of_le zero_lt_one hF |>.trans (by simp))⟩
  obtain ⟨htm,htr,htk⟩ := p.along ht'
  have ht0 := ht'.1
  refine ⟨?_,?_,?_⟩
  · intro z hz hzP
    have h := Readings.noise_lower (hp _ hzP) htm p.white_mass hd hb' ht' hz htr htk
      p.white_nonneg (show b ≤ q from le_max_left _ _) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht0 _)).trans
      (lower_root ha0 ht0 hn.le hz.1 h)
  · intro v hv hm
    have h := Readings.distance_lower (hp _ hv) hm hd hb' ht' htr htk
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0 _)).trans
      (lower_root ha0 ht0 he.le (norm_nonneg _) h)
  obtain ⟨z,hz,hzp,hzu⟩ := noise_upper hr hb ha hw' hc ha0 p.nonneg hF' hsize ht
  exact ⟨z,hz,hzp,upper_root ha0 ht0 (by positivity) hz.1 hzu⟩

end WBBoundary
