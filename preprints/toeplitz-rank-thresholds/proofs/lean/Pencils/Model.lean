import Mathlib.Analysis.InnerProductSpace.Spectrum
import Pencils.Interface

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


/-- Increment one coordinate of a multi-index. -/
def inc (i : ι) (x : ι → ℕ) : ι → ℕ := Function.update x i (x i + 1)

def Short (m : ι → ℕ) (i : ι) (x : ι → ℕ) : Prop := x ≤ m ∧ x i < m i

def Full (m : ι → ℕ) (g : (ι → ℕ) → H) : Prop :=
  Submodule.span ℝ (g '' Set.Iic m) = ⊤

/-- Local moment identities for a bilinear form on the Gram space. -/
def Along (m : ι → ℕ) (g : (ι → ℕ) → H) (T : Module.End ℝ H) (i : ι) : Prop :=
  ∀ x y : ι → ℕ, Short m i x → Short m i y →
    ⟪T (g (inc i x)),g y⟫ = ⟪T (g x),g (inc i y)⟫

def Hankel (m : ι → ℕ) (g : (ι → ℕ) → H) (T : Module.End ℝ H) : Prop :=
  ∀ i, Along m g T i

def Shifts (m : ι → ℕ) (g : (ι → ℕ) → H) (A : ι → Module.End ℝ H) : Prop :=
  ∀ i, (A i).IsSymmetric ∧ ∀ x, Short m i x → A i (g x) = g (inc i x)

/-- Strict rank inequalities. A missing kind of tuple imposes no condition. -/
def Below (m : ι → ℕ) (r : ℕ) : Prop :=
  (∀ i j, i ≠ j → 2 ≤ m i → 2 ≤ m j → r + 2 < 2*(m i + m j)) ∧
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → r + 2 < 2*(m i + m j + m k))

/-- Change only the index coordinates, preserving all admissible compressions. -/
def Charts (ι H : Type) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] : Prop :=
  ∀ (m : ι → ℕ) (g : (ι → ℕ) → H), (∀ i, 1 ≤ m i) →
    Full m g → Hankel m g 1 →
    ∃ (f : (ι → ℕ) → H) (A : ι → Module.End ℝ H),
       Full m f ∧ Shifts m f A ∧
       ∀ T : Module.End ℝ H, T.IsSymmetric → Hankel m f T → Hankel m g T

end Pencils
