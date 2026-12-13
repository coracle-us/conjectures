import CutFour.BoxCorner

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


theorem completion_no_psd {C : Out} (hh : C.IsHermitian) (hb : 0 < B C) (hd : 0 < D₀ C)
    (h₁ : 0 ≤ d₁ C) (h₂ : 0 ≤ d₂ C) (h₃ : 0 ≤ d₃ C) (h₄ : 0 ≤ d₄ C) :
    (∃ D, Completes C D) ↔ ‖link C‖ ≤ Real.sqrt (d₁ C*d₂ C) + Real.sqrt (d₃ C*d₄ C) := by
  have hA (z : ℂ) : (tri₁ C z).PosSemidef ↔
      ‖z - g C * h C / (B C : ℂ)‖ ≤ Real.sqrt (d₁ C * d₂ C) / B C :=
    disk hb h₁ h₂ z
  have hB (z : ℂ) : (tri₂ C z).PosSemidef ↔
      ‖z - k C * l C / (D₀ C : ℂ)‖ ≤ Real.sqrt (d₃ C * d₄ C) / D₀ C :=
    disk hd h₃ h₄ z
  rw [exists_cycle hh]
  simp only [cycle_iff,hA,hB]
  rw [disks_meet _ _ (div_nonneg (Real.sqrt_nonneg _) hb.le)
      (div_nonneg (Real.sqrt_nonneg _) hd.le),disk_scale _ _ _ _ hb hd,
        square_flip hb hd (mul_nonneg h₁ h₂) (mul_nonneg h₃ h₄) (norm_nonneg _) (eliminate C)]
  exact sq_le_sq₀ (norm_nonneg _) (by positivity)

theorem corner_completion {C : Out} (hh : C.IsHermitian) (hC : Corner C) :
    ∃ D, Completes C D := by
  have hb : 0 < B C := by rw [B,hC 2 3 (by decide)]; norm_num
  have hd : 0 < D₀ C := by rw [D₀,hC 0 1 (by decide)]; norm_num
  obtain ⟨h₁,h₂,h₃,h₄⟩ := corner_minors hC
  exact (completion_no_psd hh hb hd (by rw [h₁];positivity) (by rw [h₂];positivity)
    (by rw [h₃];positivity) (by rw [h₄];positivity)).mpr (corner_estimate hC)

theorem completion_combo {C F : Out} {D X : Five} (h : Completes C D) (k : Completes F X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Completes (a • C+b • F) (a • D+b • X) := by
  refine ⟨(h.psd.smul ha).add (k.psd.smul hb),fun i => ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,h.diag,k.diag,← add_smul,hab,one_smul]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e02,k.e02]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e03,k.e03]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e04,k.e04]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e12,k.e12]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e13,k.e13]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e14,k.e14]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e24,k.e24]
  · simp only [Matrix.add_apply,Matrix.smul_apply,h.e34,k.e34]

end CutTorus
