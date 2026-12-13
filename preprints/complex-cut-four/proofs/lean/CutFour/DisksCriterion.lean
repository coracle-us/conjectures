import CutFour.DisksCycle
import CutFour.DisksGeometry

/-! # Closed disks, open disks and tangency for the five-row completion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

variable {C : Out}

theorem disk₁ (hp : C.PosSemidef) (hc : ∀ i, C i i = 1) (hb : 0 < B C) (z : ℂ) :
    (tri₁ C z).PosSemidef ↔
      ‖z - g C * h C / (B C : ℂ)‖ ≤ Real.sqrt (d₁ C * d₂ C) / B C := by
  obtain ⟨h₁,h₂,_⟩ := minors_nonneg hp hc
  exact disk hb h₁ h₂ z

theorem disk₂ (hp : C.PosSemidef) (hc : ∀ i, C i i = 1) (hd : 0 < D₀ C) (z : ℂ) :
    (tri₂ C z).PosSemidef ↔
      ‖z - k C * l C / (D₀ C : ℂ)‖ ≤ Real.sqrt (d₃ C * d₄ C) / D₀ C := by
  obtain ⟨_,_,h₁,h₂⟩ := minors_nonneg hp hc
  exact disk hd h₁ h₂ z

theorem disks_iff (hp : C.PosSemidef) (hc : ∀ i, C i i = 1) (hb : 0 < B C * D₀ C) :
    (∃ D, Completes C D) ↔ ‖g C * h C / (B C : ℂ) - k C * l C / (D₀ C : ℂ)‖ ≤
      Real.sqrt (d₁ C * d₂ C) / B C + Real.sqrt (d₃ C * d₄ C) / D₀ C := by
  obtain ⟨_,_,h₁,h₂⟩ := diagonal_nonneg hp hc
  have hb' := pos_of_mul_pos_left hb h₂
  have hd' := pos_of_mul_pos_right hb h₁
  rw [exists_cycle hp.isHermitian]
  simp only [cycle_iff,disk₁ hp hc hb',disk₂ hp hc hd']
  exact disks_meet _ _ (div_nonneg (Real.sqrt_nonneg _) h₁) (div_nonneg (Real.sqrt_nonneg _) h₂)

theorem disks_pd_iff (hp : C.PosDef) (hc : ∀ i, C i i = 1) :
    (∃ D, Completes C D ∧ D.PosDef) ↔ ‖g C * h C / (B C : ℂ) - k C * l C / (D₀ C : ℂ)‖ <
      Real.sqrt (d₁ C * d₂ C) / B C + Real.sqrt (d₃ C * d₄ C) / D₀ C := by
  obtain ⟨_,_,hb,hd⟩ := diagonal_pos hp hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := minors_pos hp hc
  have hA (z : ℂ) : (tri₁ C z).PosDef ↔
      ‖z - g C * h C / (B C : ℂ)‖ < Real.sqrt (d₁ C * d₂ C) / B C :=
    open_disk hb h₁ h₂ z
  have hE (z : ℂ) : (tri₂ C z).PosDef ↔
      ‖z - k C * l C / (D₀ C : ℂ)‖ < Real.sqrt (d₃ C * d₄ C) / D₀ C :=
    open_disk hd h₃ h₄ z
  rw [exists_cycle_pd hp.isHermitian]
  simp only [cycle_pd_iff,hA,hE]
  exact open_disks_meet _ _ (div_pos (Real.sqrt_pos.mpr (mul_pos h₁ h₂)) hb)
    (div_pos (Real.sqrt_pos.mpr (mul_pos h₃ h₄)) hd)

theorem tangent_iff (hp : C.PosDef) (hc : ∀ i, C i i = 1) :
    ((∃ D, Completes C D) ∧ ¬ ∃ D, Completes C D ∧ D.PosDef) ↔
      ‖g C * h C / (B C : ℂ) - k C * l C / (D₀ C : ℂ)‖ =
      Real.sqrt (d₁ C * d₂ C) / B C + Real.sqrt (d₃ C * d₄ C) / D₀ C := by
  obtain ⟨_,_,hb,hd⟩ := diagonal_pos hp hc
  rw [disks_iff hp.posSemidef hc (mul_pos hb hd),disks_pd_iff hp hc,not_lt,le_antisymm_iff]

end
end CutDisks
