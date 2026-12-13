import Pencils.Model

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


def domain (m : ι → ℕ) (g : (ι → ℕ) → H) (i : ι) : Submodule ℝ H :=
  Submodule.span ℝ (g '' {x | Short m i x})

def corner (m : ι → ℕ) (g : (ι → ℕ) → H) (i j : ι) : Submodule ℝ H :=
  Submodule.span ℝ (g '' {x | Short m i x ∧ Short m j x})

def Narrow (m : ι → ℕ) (g : (ι → ℕ) → H) (i j : ι) : Prop :=
  finrank ℝ (domain m g j) ≤ finrank ℝ (corner m g i j) + 1

end Pencils
