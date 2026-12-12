import FourierBall
import CompactTests

/-!
# A criterion for interior membership

A candidate that still passes every true test after subtracting tI
for some t > 0 is interior as soon as all false tests are excluded.
Half the available identity term controls nearby perturbations and
the other half ensures strict positive definiteness.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

def positives (ι : Type) : PointedCone ℝ (Operator ι) where
  carrier := {B | B.PosSemidef}
  zero_mem' := PosSemidef.zero
  add_mem' := fun ha hb => PosSemidef.add ha hb
  smul_mem' := fun r _ ha => PosSemidef.smul ha r.property

variable {α : Type} [Fintype α] {d : α → ℕ} {L : Ideal α} {U : Set (Ideal α)}
  {A B : Op d}

theorem mixed_psd (hb : B ∈ mixed d L) : B.PosSemidef := by
  classical
  suffices h : mixed d L ≤ positives (Word d) from h hb
  apply Submodule.span_le.mpr
  rintro Y ⟨P, _, x, _, rfl⟩
  exact projector_positive x

theorem identity_mixed (d : α → ℕ) (L : Ideal α) : (1 : Op d) ∈ mixed d L := by
  classical
  simpa using diagonal_mixed L (fun _ : Word d => (1:ℝ)) (fun _ => zero_le_one)

variable [DecidableEq α]

theorem scaled_ball (hd : ∀ i, 0 < d i) (L : Ideal α) {s : ℝ} (hs : 0 < s)
    (hb : B.IsHermitian) (he : ‖B‖ ≤ s * Polar.radius d) :
    s • (1 : Op d) + B ∈ mixed d L := by
  have hg : ‖s⁻¹ • B‖ ≤ Polar.radius d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact (inv_mul_le_iff₀ hs).mpr he
  have hm := PointedCone.smul_mem _ hs.le
    (Polar.ball_mixed hd L (hb.smul (show IsSelfAdjoint s⁻¹ from rfl)) hg)
  rwa [smul_add, smul_inv_smul₀ hs.ne'] at hm

theorem nearby_slack (hd : ∀ i, 0 < d i) (ha : A.IsHermitian)
    {s : ℝ} (hs : 0 < s) (hsl : A - (s+s) • (1 : Op d) ∈ mixed d L)
    (hb : B.IsHermitian) (he : ‖B - A‖ ≤ s * Polar.radius d) :
    B - s • (1 : Op d) ∈ mixed d L := by
  have hm := Submodule.add_mem _ hsl (scaled_ball hd L hs (hb.sub ha) he)
  have h : A - (s+s) • (1 : Op d) + (s • (1 : Op d) + (B - A)) = B - s • (1 : Op d) := by
    rw [add_smul]
    abel
  rwa [h] at hm

omit [DecidableEq α] in
theorem positive_slack {s : ℝ} (hs : 0 < s) (hm : B - s • (1 : Op d) ∈ mixed d L) :
    B.PosDef ∧ B ∈ mixed d L := by
  have he : s • (1 : Op d) + (B - s • (1 : Op d)) = B := by abel
  have hp := (PosDef.one.smul hs).add_posSemidef (mixed_psd hm)
  have hc := Submodule.add_mem _ (PointedCone.smul_mem _ hs.le (identity_mixed _ _)) hm
  rw [he] at hp hc
  exact ⟨hp, hc⟩

def region (d : α → ℕ) (U : Set (Ideal α)) : Set (Op d) :=
  interior {B | B.IsHermitian → B.trace = 1 → B.PosDef ∧ profile (pure d) B = U}

def Inside (d : α → ℕ) (U : Set (Ideal α)) (A : Op d) : Prop :=
  A.IsHermitian ∧ A.trace = 1 ∧ A ∈ region d U

theorem Inside.center (h : Inside d U A) : A.PosDef ∧ profile (pure d) A = U :=
  interior_subset h.2.2 h.1 h.2.1

theorem Inside.density (h : Inside d U A) : Density A :=
  ⟨h.center.1.posSemidef, h.2.1⟩

theorem Inside.ball (h : Inside d U A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : Op d, B.IsHermitian → B.trace = 1 →
      ‖B - A‖ < ε → B.PosDef ∧ profile (pure d) B = U := by
  obtain ⟨ε, hp, hε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.2.2)
  refine ⟨ε, hp, fun B hb ht hd => hε ?_ hb ht⟩
  rwa [Metric.mem_ball, dist_eq_norm]

end
end PartitionClasses.Labels
