import FourierExpansion
import Mathlib.Analysis.Matrix.Normed

/-!
# An explicit ball in every product cone

With the entrywise sup norm the Hermitian ball of radius 4ⁿ / ∏ᵢ(8dᵢ)
about I is contained in every fixed-partition cone. The estimate also
holds pointwise on the boundary of the ball.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Polar
noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {α : Type} [Fintype α] {d : α → ℕ}

def radius (d : α → ℕ) : ℝ := scale α / mass d

theorem radius_pos (hd : ∀ i, 0 < d i) : 0 < radius d :=
  div_pos (scale_pos α) (mass_pos hd)

def weights (B : Op d) : Weights d :=
  (((mass d)⁻¹ : ℝ) : ℂ) • (1 : Weights d) +
    (((scale α)⁻¹ : ℝ) : ℂ) • raw B

theorem weights_nonneg (hd : ∀ i, 0 < d i) {B : Op d}
    (hb : ∀ u v, ‖B u v‖ ≤ radius d) (u v : Word d) (z : Phases α) :
    0 ≤ (weights B u v z).re := by
  have hs := scale_pos α
  have hm := mass_pos hd
  have hle : |(B u v * character z).re| ≤ radius d := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, character_norm, mul_one]
    exact hb _ _
  have hn := (abs_le.mp hle).1
  simp only [weights, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, raw]
  unfold radius at hn
  field_simp at hn ⊢
  linarith

variable [DecidableEq α]

theorem synth_weights (hd : ∀ i, 0 < d i) (B : Op d) :
    synthesis d (weights B) = 1 + B := by
  have hm : (mass d:ℂ) ≠ 0 := by exact_mod_cast (mass_pos hd).ne'
  have hs : (scale α:ℂ) ≠ 0 := by exact_mod_cast (scale_pos α).ne'
  rw [weights, map_add, map_smul, map_smul, synth_unit, synth_raw, Complex.ofReal_inv,
    Complex.ofReal_inv, inv_smul_smul₀ hm, inv_smul_smul₀ hs]

theorem entry_ball (hd : ∀ i, 0 < d i) (P : Setoid α) {B : Op d}
    (hh : B.IsHermitian) (hb : ∀ u v, ‖B u v‖ ≤ radius d) : 1 + B ∈ fixed d P := by
  rw [← synth_weights hd]
  refine synth_fixed P ?_ (weights_nonneg hd hb)
  rw [synth_weights hd]
  exact PosSemidef.one.isHermitian.add hh

theorem ball_fixed (hd : ∀ i, 0 < d i) (P : Setoid α) {B : Op d}
    (hh : B.IsHermitian) (hb : ‖B‖ ≤ radius d) : 1 + B ∈ fixed d P :=
  entry_ball hd P hh fun _ _ => (Matrix.norm_entry_le_entrywise_sup_norm B).trans hb

theorem ball_mixed (hd : ∀ i, 0 < d i) (L : Ideal α) {B : Op d}
    (hh : B.IsHermitian) (hb : ‖B‖ ≤ radius d) : 1 + B ∈ mixed d L := by
  obtain ⟨P, hp⟩ := L.property
  exact fixed_le_mixed hp (ball_fixed hd P hh hb)

end
end PartitionClasses.Labels.Polar
