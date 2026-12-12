import ConeSlack

/-!
# White mixing and strict classes

Every realized profile persists for all sufficiently small positive
white admixtures. These states are positive definite and interior in
the affine space of trace-one Hermitian matrices.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}
  {U : Set (Ideal α)} {A B : Op d}

def ambient (d : α → ℕ) := Fintype.card (Word d)

theorem ambient_pos (hd : ∀ i, 0 < d i) : 0 < ambient d :=
  Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hd i⟩⟩

def dilute (B : Op d) (p : ℝ) : Op d :=
  (1-p) • B + (p / (ambient d : ℝ)) • (1 : Op d)

theorem dilute_zero (B : Op d) : dilute B 0 = B := by simp [dilute]

theorem dilute_continuous (B : Op d) : Continuous (dilute B) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    ((continuous_id.div_const _).smul continuous_const)

theorem dilute_trace (hd : ∀ i, 0 < d i) (ht : B.trace = 1) (p : ℝ) :
    (dilute B p).trace = 1 := by
  have hn : (ambient d:ℂ) ≠ 0 := by exact_mod_cast (ambient_pos hd).ne'
  rw [dilute, trace_add, trace_smul, trace_smul, ht, trace_one, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
    show Fintype.card (Word d) = ambient d from rfl, div_mul_cancel₀ _ hn, mul_one,
    Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]

variable [Nonempty α]

theorem slack_inside (hd : ∀ i, 0 < d i) (hu : U.Nonempty)
    (ha : A.IsHermitian) (ht : A.trace = 1) (hr : profile (pure d) A ⊆ U)
    {t : ℝ} (hp : 0 < t) (hs : ∀ L ∈ U, A - t • (1 : Op d) ∈ mixed d L) :
    Inside d U A := by
  obtain ⟨ε, he, hn⟩ := Metric.isOpen_iff.mp (rejected_open d U) A hr
  let s := t/2
  have hpos : 0 < s := half_pos hp
  have hs' : s+s = t := add_halves _
  refine ⟨ha, ht, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨min ε (s * Polar.radius d), lt_min he (mul_pos hpos (Polar.radius_pos hd)), ?_⟩)⟩
  intro B hb hh hb1
  have hnear := lt_min_iff.mp (Metric.mem_ball.mp hb)
  have hnorm : ‖B-A‖ ≤ s * Polar.radius d := by
    rw [← dist_eq_norm]
    exact hnear.2.le
  have htrue (L : Ideal α) (hl : L ∈ U) : B.PosDef ∧ B ∈ mixed d L :=
    positive_slack hpos (nearby_slack hd ha hpos (by rw [hs']; exact hs L hl) hh hnorm)
  obtain ⟨L, hl⟩ := hu
  exact ⟨(htrue L hl).1, Set.Subset.antisymm (hn (Metric.mem_ball.mpr hnear.1))
    (fun M hm => (profile_iff_mixed hb1).mpr (htrue M hm).2)⟩

theorem dilute_inside (hd : ∀ i, 0 < d i) (hb : Density B)
    {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) (hu : U.Nonempty)
    (hyes : U ⊆ profile (pure d) B) (hno : profile (pure d) (dilute B p) ⊆ U) :
    Inside d U (dilute B p) := by
  have hn : (0:ℝ) < ambient d := by exact_mod_cast ambient_pos hd
  apply slack_inside hd hu _ (dilute_trace hd hb.2 p) hno (div_pos hp hn)
  · intro L hl
    rw [dilute, add_sub_cancel_right]
    exact PointedCone.smul_mem _ (sub_nonneg.mpr hle) (profile_mixed (hyes hl))
  · exact (hb.1.isHermitian.smul (show IsSelfAdjoint (1-p) from rfl)).add
      (isHermitian_one.smul (show IsSelfAdjoint (p / (ambient d : ℝ)) from rfl))

theorem small_white (hd : ∀ i, 0 < d i) (hb : Density B) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 0 < p → p < η →
      Inside d (profile (pure d) B) (dilute B p) := by
  have ho := (rejected_open d (profile (pure d) B)).preimage (dilute_continuous B)
  have hz : profile (pure d) (dilute B 0) ⊆ profile (pure d) B := by rw [dilute_zero]
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨min 1 ε, lt_min zero_lt_one he, fun p hp hle => ?_⟩
  obtain ⟨hp1, hpε⟩ := lt_min_iff.mp hle
  refine dilute_inside hd hb hp hp1.le hb.isLabel.1 (Set.Subset.refl _) (hs ?_)
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]

theorem inside_exists (hd : ∀ i, 0 < d i) (h : Realizes d U) : ∃ A, Inside d U A := by
  obtain ⟨B, hb, rfl⟩ := h
  obtain ⟨η, hp, hs⟩ := small_white hd hb
  exact ⟨_, hs (η/2) (half_pos hp) (half_lt_self hp)⟩

end
end PartitionClasses.Labels
