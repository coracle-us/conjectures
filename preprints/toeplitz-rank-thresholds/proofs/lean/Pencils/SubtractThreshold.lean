import Pencils.SubtractReal
import Pencils.SubtractCircle

/-! At or below the first threshold, finite positive representation is
equivalent to rank-length representation. For a nonzero matrix this is
also equivalent to its column space meeting the evaluation locus. -/
noncomputable section
namespace Pencils
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (hreal : ∀ (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ),
    (∀ i, 1 ≤ m i) → M.PosSemidef → MatrixHankel m M → Below m M.rank → RealAtoms m M)
  {m : ι → ℕ} {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

include hreal

theorem real_threshold_atoms
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) : RealSum m R ↔ RealAtoms m R := by
  refine real_sum_iff_atoms ?_ hp hh
  intro N hp' hh' he
  exact hreal m N hm hp' hh' (by rwa [← he,Nat.add_sub_cancel] at hr)

theorem circle_threshold_atoms
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) : CircleSum m T ↔ CircleAtoms m T := by
  refine circle_sum_iff_atoms ?_ hp ht
  intro N hp' ht' he
  exact toeplitz_of_real hreal m N hm hp' ht' (by rwa [← he,Nat.add_sub_cancel] at hr)

theorem real_threshold_range
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hne : R ≠ 0) : RealSum m R ↔ RealInRange m R := by
  refine ⟨fun h ↦ h.in_range (mt Reduction.zero_of_rank_zero hne),
    fun h ↦ ⟨R.rank,real_atoms_of_range ?_ hp hh h⟩⟩
  intro N hp' hh' he
  exact hreal m N hm hp' hh' (by rwa [← he,Nat.add_sub_cancel] at hr)

theorem circle_threshold_range
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hne : T ≠ 0) : CircleSum m T ↔ CircleInRange m T := by
  refine ⟨fun h ↦ h.in_range (mt Reduction.zero_of_rank_zero hne),
    fun h ↦ ⟨T.rank,circle_atoms_of_range ?_ hp ht h⟩⟩
  intro N hp' ht' he
  exact toeplitz_of_real hreal m N hm hp' ht' (by rwa [← he,Nat.add_sub_cancel] at hr)

theorem real_threshold_atoms_iff_range
    (hp : R.PosSemidef) (hh : MatrixHankel m R) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (R.rank - 1)) (hne : R ≠ 0) : RealAtoms m R ↔ RealInRange m R :=
  (real_threshold_atoms hreal hp hh hm hr).symm.trans (real_threshold_range hreal hp hh hm hr hne)

theorem circle_threshold_atoms_iff_range
    (hp : T.PosSemidef) (ht : MatrixToeplitz m T) (hm : ∀ i, 1 ≤ m i)
    (hr : Below m (T.rank - 1)) (hne : T ≠ 0) : CircleAtoms m T ↔ CircleInRange m T :=
  (circle_threshold_atoms hreal hp ht hm hr).symm.trans (circle_threshold_range hreal hp ht hm hr hne)

end Pencils
