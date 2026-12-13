import Pencils.ExtremeBox

/-! At the first rank threshold above one, failure of finite positive
representation is equivalent to extremality and to the absence of any
independent structured Hermitian direction on the support. -/
noncomputable section
namespace Pencils
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
    (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
  {m : ι → ℕ} {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

include hreal

theorem real_extreme_iff
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) :
    ¬ RealSum m R ↔ ∀ P : Matrix (Grid m) (Grid m) ℝ,
      P.PosSemidef → MatrixHankel m P → P.mulVecLin.range ≤ R.mulVecLin.range →
      ∃ c : ℝ, 0 ≤ c ∧ P = c • R := by
  refine (not_congr (real_threshold_range hreal hp hh hm hr (Extreme.ne_zero_of_rank hgt))).trans ?_
  exact (Extreme.real_minimal
    (fun N hN hN' hl ↦ ⟨N.rank,hreal m N hm hN hN' (Extreme.smaller hr hl)⟩) hgt).trans
    (Extreme.positive_iff_minimal (Extreme.hankel_closed _) hp hh).symm

theorem circle_extreme_iff
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) :
    ¬ CircleSum m T ↔ ∀ P : Matrix (Grid m) (Grid m) ℂ,
      P.PosSemidef → MatrixToeplitz m P → P.mulVecLin.range ≤ T.mulVecLin.range →
      ∃ c : ℝ, 0 ≤ c ∧ P = (c : ℂ) • T := by
  refine (not_congr (circle_threshold_range hreal hp ht hm hr (Extreme.ne_zero_of_rank hgt))).trans ?_
  exact (Extreme.circle_minimal
    (fun N hN hN' hl ↦ ⟨N.rank,toeplitz_of_real hreal m N hm hN hN' (Extreme.smaller hr hl)⟩)
    hgt).trans (Extreme.positive_iff_minimal (Extreme.toeplitz_closed _) hp ht).symm

theorem real_hermitian_iff
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) :
    ¬ RealSum m R ↔ ∀ P : Matrix (Grid m) (Grid m) ℝ,
      P.IsHermitian → MatrixHankel m P → P.mulVecLin.range ≤ R.mulVecLin.range →
      ∃ c : ℝ, P = c • R :=
  (real_extreme_iff hreal hp hh hm hr hgt).trans
    (Extreme.positive_iff_hermitian (Extreme.hankel_closed _) hp hh)

theorem circle_hermitian_iff
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) :
    ¬ CircleSum m T ↔ ∀ P : Matrix (Grid m) (Grid m) ℂ,
      P.IsHermitian → MatrixToeplitz m P → P.mulVecLin.range ≤ T.mulVecLin.range →
      ∃ c : ℝ, P = (c : ℂ) • T :=
  (circle_extreme_iff hreal hp ht hm hr hgt).trans
    (Extreme.positive_iff_hermitian (Extreme.toeplitz_closed _) hp ht)

theorem real_decomposition_iff
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) :
    ¬ RealSum m R ↔ Extreme.DecompositionRay (MatrixHankel m) R :=
  (real_extreme_iff hreal hp hh hm hr hgt).trans
    (Extreme.positive_iff_decomposition (Extreme.hankel_closed _) hp hh)

theorem circle_decomposition_iff
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) :
    ¬ CircleSum m T ↔ Extreme.DecompositionRay (MatrixToeplitz m) T :=
  (circle_extreme_iff hreal hp ht hm hr hgt).trans
    (Extreme.positive_iff_decomposition (Extreme.toeplitz_closed _) hp ht)

end Pencils
