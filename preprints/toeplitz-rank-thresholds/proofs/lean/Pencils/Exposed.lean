import Pencils.ExposedSOS

/-! A positive Gram projector exposes the nonrepresentable ray. In the
Toeplitz model its trigonometric sum of squares is uniformly positive. -/
noncomputable section
namespace Pencils
open Matrix Exposure
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
    (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
  {m : ι → ℕ} {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

include hreal

theorem circle_exposed
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) (hn : ¬ CircleSum m T) :
    ∃ Q W : Matrix (Grid m) (Grid m) ℂ,
      Certificate (MatrixToeplitz m) T Q W ∧
      (∀ ζ, pairing W (Cayley.outer (evalPhase m ζ)) = phaseSOS m Q ζ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ζ, (∀ i, ‖ζ i‖ = 1) → δ ≤ phaseSOS m Q ζ := by
  obtain ⟨Q,W,h⟩ := exists_certificate
    (show Extreme.PositiveRay (MatrixToeplitz m) T from (circle_extreme_iff hreal hp ht hm hr hgt).mp hn)
  refine ⟨Q,W,h,phase_identity h,phase_uniform ?_⟩
  intro ζ hz
  rw [← phase_identity h]
  apply h.strict
  intro he
  exact hn ((circle_threshold_range hreal hp ht hm hr (Extreme.ne_zero_of_rank hgt)).mpr ⟨ζ,hz,he⟩)

theorem real_exposed
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) (hn : ¬ RealSum m R) :
    ∃ Q W : Matrix (Grid m) (Grid m) ℝ,
      Certificate (MatrixHankel m) R Q W ∧
      (∀ u v, pairing W (vecMulVec (evalReal m u v) (evalReal m u v)) = realSOS m Q u v) ∧
      ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → 0 < realSOS m Q u v := by
  obtain ⟨Q,W,h⟩ := exists_certificate
    (show Extreme.PositiveRay (MatrixHankel m) R from (real_extreme_iff hreal hp hh hm hr hgt).mp hn)
  refine ⟨Q,W,h,real_identity h,?_⟩
  intro u v huv
  rw [← real_identity h]
  apply h.strict (w := evalReal m u v)
  intro he
  exact hn ((real_threshold_range hreal hp hh hm hr (Extreme.ne_zero_of_rank hgt)).mpr ⟨u,v,huv,he⟩)

end Pencils
