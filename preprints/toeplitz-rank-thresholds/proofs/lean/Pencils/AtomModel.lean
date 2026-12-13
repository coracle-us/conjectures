import Pencils.Factors
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank-length decompositions of real multihankel matrices on finite grids. -/

noncomputable section
namespace Pencils

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The full integer box, as a finite type. -/
abbrev Grid (m : ι → ℕ) := (i : ι) → Fin (m i + 1)

/-- Evaluation of the multihomogeneous monomial indexed by x. -/
def evalReal (m : ι → ℕ) (u v : ι → ℝ) (x : Grid m) : ℝ :=
  ∏ i, u i ^ (m i - (x i).val) * v i ^ (x i).val

/-- Matrix entries depend only on coordinatewise sums of the two indices. -/
def MatrixHankel (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) : Prop :=
  ∀ x y z w : Grid m, (∀ i, (x i).val + (y i).val = (z i).val + (w i).val) →
    M x y = M z w

/-- Precisely rank many positive weighted evaluation projectors. -/
def RealAtoms (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) : Prop :=
  ∃ (a : Fin M.rank → ℝ) (u v : Fin M.rank → ι → ℝ),
    (∀ t, 0 < a t) ∧ (∀ t i, u t i ≠ 0 ∨ v t i ≠ 0) ∧
    ∀ x y, M x y = ∑ t, a t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y

end Pencils
