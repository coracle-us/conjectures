import Pencils.AtomModel

/-! Real evaluation-projector representations of arbitrary finite length. -/
noncomputable section
namespace Pencils

variable {ι : Type} [Fintype ι]

def RealTerms (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) (n : ℕ) : Prop :=
  ∃ (a : Fin n → ℝ) (u v : Fin n → ι → ℝ),
    (∀ t, 0 < a t) ∧ (∀ t i, u t i ≠ 0 ∨ v t i ≠ 0) ∧
    ∀ x y, M x y = ∑ t, a t * evalReal m (u t) (v t) x * evalReal m (u t) (v t) y

def RealSum (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℝ) : Prop :=
  ∃ n : ℕ, RealTerms m M n

end Pencils
