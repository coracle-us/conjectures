import Pencils.ExposedCertificate

/-! The exposing evaluation is explicitly a trigonometric sum of squares,
with a uniform positive margin on the whole phase torus when the range
contains no phase vector. -/
noncomputable section
namespace Pencils.Exposure
open Matrix Finset
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

def phaseSOS (m : ι → ℕ) (Q : Matrix (Grid m) (Grid m) ℂ) (ζ : ι → ℂ) : ℝ :=
  ∑ x, ‖∑ y, Q x y * ∏ i, ζ i ^ (y i).val‖ ^ 2

def realSOS (m : ι → ℕ) (Q : Matrix (Grid m) (Grid m) ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ x, (∑ y, Q x y * ∏ i, u i ^ (m i - (y i).val) * v i ^ (y i).val) ^ 2


theorem phaseSOS_continuous (Q : Matrix (Grid m) (Grid m) ℂ) : Continuous (phaseSOS m Q) := by
  unfold phaseSOS
  fun_prop

theorem phase_uniform {Q : Matrix (Grid m) (Grid m) ℂ}
    (h : ∀ ζ, (∀ i, ‖ζ i‖ = 1) → 0 < phaseSOS m Q ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ, (∀ i, ‖ζ i‖ = 1) → δ ≤ phaseSOS m Q ζ := by
  let s := {ζ : ι → ℂ | ∀ i, ‖ζ i‖ = 1}
  have hc : IsCompact s := by
    simpa only [s,Metric.mem_sphere,dist_zero_right] using
      (isCompact_pi_infinite (s := fun _ : ι ↦ Metric.sphere (0:ℂ) 1)
        (fun _ ↦ isCompact_sphere _ _))
  have hn : s.Nonempty := ⟨fun _ ↦ 1,fun _ ↦ norm_one⟩
  obtain ⟨ζ,hζ,he⟩ := hc.exists_isMinOn hn (phaseSOS_continuous Q).continuousOn
  exact ⟨_,h ζ hζ,fun _ hv ↦ he hv⟩

theorem phase_identity {T Q W : Matrix (Grid m) (Grid m) ℂ}
    (h : Certificate (MatrixToeplitz m) T Q W) (ζ : ι → ℂ) :
    pairing W (Cayley.outer (evalPhase m ζ)) = phaseSOS m Q ζ := by
  rw [h.gram,Cayley.outer,pairing_outer]
  rfl

theorem real_identity {R Q W : Matrix (Grid m) (Grid m) ℝ}
    (h : Certificate (MatrixHankel m) R Q W) (u v : ι → ℝ) :
    pairing W (vecMulVec (evalReal m u v) (evalReal m u v)) = realSOS m Q u v := by
  rw [h.gram]
  have he := pairing_outer Q (evalReal m u v)
  simpa only [star_trivial,Real.norm_eq_abs,sq_abs,realSOS,Matrix.mulVec,dotProduct,evalReal] using he

end Pencils.Exposure
