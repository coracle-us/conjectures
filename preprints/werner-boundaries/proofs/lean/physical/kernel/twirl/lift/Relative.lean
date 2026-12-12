import Reference

/-! # A relative form of the upper correction argument -/
noncomputable section
namespace WBBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : PointedCone ℝ X} {V : Submodule ℝ X} {L : Readings X}
  {B E A W u : X} {a : ℕ} {μ r M c t s z z' : ℝ}

variable [FiniteDimensional ℝ X]

theorem sharp_relative {d : ℝ} (ha0 : 0 < a) (hd : 0 < d)
    (hp : ∀ v ∈ P, Power a (d * L.mass v) (L.R v) (L.K v))
    (p : Path L B E W μ s) (hw : ∃ c : ℝ, 0 < c ∧ c • W - A ∈ P)
    (hr : 0 < r) (hb : Absorbs P B V r) (ha : Approximation P V E A a M) :
    ∃ l h δ : ℝ, 0 < l ∧ 0 < h ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc 0 δ,
      Bounds L P (ray B E μ t) W (l * t ^ exponent a) (h * t ^ exponent a) := by
  obtain ⟨c,hc,hw'⟩ := hw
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
