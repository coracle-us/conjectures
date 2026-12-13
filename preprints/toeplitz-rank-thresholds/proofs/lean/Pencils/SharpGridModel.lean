import Pencils.InverseModel

/-! A real obstruction expressed on the full grid. -/

noncomputable section
namespace Pencils.Sharp

/-- A real positive semidefinite multihankel matrix of rank r admitting
no finite positive sum of real binary evaluation projectors. -/
def AtRank {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (r : ℕ) : Prop :=
  ∃ M : Matrix (Grid m) (Grid m) ℝ, M.PosSemidef ∧ MatrixHankel m M ∧
    M.rank = r ∧ ¬ RealSum m M

end Pencils.Sharp
