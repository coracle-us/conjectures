import Pencils.Model

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


def OneRow (m : ι → ℕ) (w : (ι → ℕ) → ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → ℕ), Short m i x → Short m i y →
    w (inc i x) * w y = w x * w (inc i y)

def Factors (m : ι → ℕ) (g : (ι → ℕ) → H) : Prop :=
  ∃ w : Fin (finrank ℝ H) → (ι → ℕ) → ℝ,
    (∀ t, OneRow m (w t)) ∧
    ∀ x y : ι → ℕ, x ≤ m → y ≤ m → ⟪g x,g y⟫ = ∑ t, w t x * w t y

def GramThreshold (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (m : ι → ℕ) (g : (ι → ℕ) → H), (∀ i, 1 ≤ m i) → Full m g → Hankel m g 1 →
    Below m (finrank ℝ H) → Factors m g

end Pencils
