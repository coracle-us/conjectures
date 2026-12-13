import Pencils.Toeplitz

/-! Rank-length phase decompositions use independent vectors and distinct points. -/
noncomputable section
namespace Pencils
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {T : Cayley.Mat m}

def phaseMatrix (m : ι → ℕ) {N : ℕ} (ζ : Fin N → ι → ℂ) : Matrix (Grid m) (Fin N) ℂ :=
  Matrix.of fun x j ↦ evalPhase m (ζ j) x

theorem phase_rank_le {N : ℕ} {a : Fin N → ℝ} {ζ : Fin N → ι → ℂ}
    (h : ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y)) :
    T.rank ≤ (phaseMatrix m ζ).rank := by
  let W : Matrix (Fin N) (Grid m) ℂ :=
    Matrix.of fun t y ↦ (a t : ℂ) * conj (evalPhase m (ζ t) y)
  have he : T = phaseMatrix m ζ * W := by
    ext x y
    rw [h,Matrix.mul_apply]
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [phaseMatrix,W,Matrix.of_apply]
    ring
  exact (congrArg Matrix.rank he).le.trans (Matrix.rank_mul_le_left _ _)

theorem minimum_length {N : ℕ} {a : Fin N → ℝ} {ζ : Fin N → ι → ℂ}
    (h : ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y)) :
    T.rank ≤ N :=
  (phase_rank_le h).trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)

theorem phase_independent {a : Fin T.rank → ℝ} {ζ : Fin T.rank → ι → ℂ}
    (h : ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y)) :
    LinearIndependent ℂ (fun t ↦ evalPhase m (ζ t)) := by
  change LinearIndependent ℂ (phaseMatrix m ζ).col
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_cols]
  exact le_antisymm ((Fintype.card_fin _).le.trans (phase_rank_le h)) (Matrix.rank_le_card_width _)

theorem CircleAtoms.distinct (h : CircleAtoms m T) :
    ∃ (a : Fin T.rank → ℝ) (ζ : Fin T.rank → ι → ℂ),
      (∀ t, 0 < a t) ∧ (∀ t i, ‖ζ t i‖ = 1) ∧ Function.Injective ζ ∧
      LinearIndependent ℂ (fun t ↦ evalPhase m (ζ t)) ∧
      ∀ x y, T x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y) := by
  obtain ⟨a,ζ,ha,hz,he⟩ := h
  have hi := phase_independent he
  exact ⟨a,ζ,ha,hz,fun i j hij ↦ hi.injective (congrArg (evalPhase m) hij),hi,he⟩

end Pencils
