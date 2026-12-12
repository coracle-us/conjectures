import Repair
import WitnessCone

/-!
# Exact atom profile and the sharp additive threshold

The separating witness covers all fitting palettes. The upper bound
uses tightness, and includes the two-color endpoint.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {q : ℕ} {H : Ideal α}

theorem X_profile (h : Proper H) (f : Fits H q) (L : Ideal α) :
    X H q ∈ mixed (uniform α q) L ↔ ¬ L ≤ H :=
  ⟨fun hx hle => X_excluded h f (mixed_mono hle hx), fun hl => X_mixed hl q⟩

theorem rho_profile (h : Proper H) (f : Fits H q) (L : Ideal α) :
    L ∈ profile (pure (uniform α q)) (rho H q) ↔ ¬ L ≤ H := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  exact (rho_profile_iff_mixed h L).trans (X_profile h f L)

theorem boundary_mixed (h : Proper H) (t : Tight H q) :
    X H q + boundary H q • (1 : Space α q) ∈ mixed (uniform α q) H := by
  obtain ⟨f, σ, he⟩ := t
  refine add_diagonal _ (diagonal_mixed H) (repair_mixed h f σ) ?_ ?_
  · intro u v huv
    rw [repair_off h f σ huv]
    simp [huv]
  · intro w
    refine ⟨_, _, repair_diag σ w, ?_, repair_budget h f he w⟩
    rw [Matrix.add_apply, Matrix.smul_apply, X_diag h, one_apply_eq,
      Complex.real_smul, mul_one, Complex.ofReal_add]

theorem noise_iff (h : Proper H) (t : Tight H q) (ε : ℝ) :
    X H q + ε • (1 : Space α q) ∈ mixed (uniform α q) H ↔ boundary H q ≤ ε := by
  refine ⟨noise_lower h t.1, fun he => ?_⟩
  have hr := PointedCone.smul_mem (mixed (uniform α q) H)
    (sub_nonneg.mpr he) (I_mixed H q)
  have ha := Submodule.add_mem _ (boundary_mixed h t) hr
  rwa [add_assoc, ← add_smul, add_sub_cancel] at ha

end
end PartitionClasses.Labels
