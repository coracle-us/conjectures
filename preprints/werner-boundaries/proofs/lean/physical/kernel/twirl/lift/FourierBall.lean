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

namespace WBBoundary.Lift.Polar
noncomputable section
open WBDispersion WBDispersion.Permutations WBBoundary.Physical
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {α : Type} [Fintype α] {β : Type} [DecidableEq β] [Fintype β] [Nonempty β]

def radius (α β : Type) [Fintype α] [Fintype β] : ℝ := scale α / mass α β

omit [DecidableEq β] in
theorem radius_pos : 0 < radius α β :=
  div_pos (scale_pos α) (mass_pos α β)

def weights (B : Operator α β) : Weights α β :=
  (((mass α β)⁻¹ : ℝ) : ℂ) • (1 : Weights α β) +
    (((scale α)⁻¹ : ℝ) : ℂ) • raw B

omit [DecidableEq β] in
theorem weights_nonneg {B : Operator α β}
    (hb : ∀ u v, ‖B u v‖ ≤ radius α β) (u v : Word α β) (z : Phases α) :
    0 ≤ (weights B u v z).re := by
  have hs := scale_pos α
  have hm := mass_pos α β
  have hle : |(B u v * character z).re| ≤ radius α β := by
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

theorem synth_weights (B : Operator α β) :
    synthesis α β (weights B) = 1 + B := by
  have hm : (mass α β:ℂ) ≠ 0 := by exact_mod_cast (mass_pos α β).ne'
  have hs : (scale α:ℂ) ≠ 0 := by exact_mod_cast (scale_pos α).ne'
  rw [weights, map_add, map_smul, map_smul, synth_unit, synth_raw, Complex.ofReal_inv,
    Complex.ofReal_inv, inv_smul_smul₀ hm, inv_smul_smul₀ hs]

theorem entry_ball (P : Setoid α) {B : Operator α β}
    (hh : B.IsHermitian) (hb : ∀ u v, ‖B u v‖ ≤ radius α β) : 1 + B ∈ tested β {P} := by
  rw [← synth_weights]
  refine synth_fixed P ?_ (weights_nonneg hb)
  rw [synth_weights]
  exact PosSemidef.one.isHermitian.add hh

theorem ball_fixed (P : Setoid α) {B : Operator α β}
    (hh : B.IsHermitian) (hb : ‖B‖ ≤ radius α β) : 1 + B ∈ tested β {P} :=
  entry_ball P hh fun _ _ => (Matrix.norm_entry_le_entrywise_sup_norm B).trans hb

end
end WBBoundary.Lift.Polar
