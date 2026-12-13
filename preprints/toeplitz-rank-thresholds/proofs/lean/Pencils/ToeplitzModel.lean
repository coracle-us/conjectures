import Pencils.AtomModel
import Mathlib.Analysis.Matrix.Order

/-! Multilevel Toeplitz matrices on the same full box as the real moment model. -/
noncomputable section
namespace Pencils
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def evalPhase (m : ι → ℕ) (ζ : ι → ℂ) (x : Grid m) : ℂ := ∏ i, ζ i ^ (x i).val

def MatrixToeplitz (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∀ x y z w : Grid m, (∀ i, (x i).val + (w i).val = (z i).val + (y i).val) →
    M x y = M z w

def CircleAtoms (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∃ (a : Fin M.rank → ℝ) (ζ : Fin M.rank → ι → ℂ),
    (∀ t, 0 < a t) ∧ (∀ t i, ‖ζ t i‖ = 1) ∧
    ∀ x y, M x y = ∑ t, (a t : ℂ) * evalPhase m (ζ t) x * conj (evalPhase m (ζ t) y)

end Pencils
