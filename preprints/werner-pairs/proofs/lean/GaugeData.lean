import BellData
import Mathlib.Analysis.Matrix.Order

/-! # One finite laboratory and a finite collection of qubits

The physical space is indexed by pairs consisting of a block basis vector
and a bit string. The separable cone consists of finite sums of product
operators with arbitrary positive semidefinite local factors.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

abbrev Lab (β : Type) := Matrix β β ℂ
abbrev Singles (ι : Type) := Lab (ι → Fin 2)
abbrev Full (β ι : Type) := Lab (β × (ι → Fin 2))

def UnitBloch {ι : Type} (v : ι → Fin 3 → ℝ) := ∀ i, ∑ a, v i a ^ 2 = 1

def spin (v : Fin 3 → ℝ) : Small := ∑ a, v a • sigma a

variable {β ι : Type} [Fintype ι]

def singletons (D : ι → Small) : Singles ι :=
  Matrix.of fun p q => ∏ i, D i (p i) (q i)

def word (w : ι → Fin 3) : Singles ι := singletons (fun i => sigma (w i))

def factor (v : ι → Fin 3 → ℝ) (w : ι → Fin 3) : ℝ := ∏ i, v i (w i)

def Separable (X : Full β ι) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (A : κ → Lab β) (D : κ → ι → Small),
    (∀ j, (A j).PosSemidef) ∧ (∀ j i, (D j i).PosSemidef) ∧
    X = ∑ j, A j ⊗ₖ singletons (D j)

variable [DecidableEq ι]

def body (B : (ι → Fin 3) → Lab β) : Full β ι :=
  ∑ w, B w ⊗ₖ word w

def eval (Y : (ι → Fin 3) → Lab β) (v : ι → Fin 3 → ℝ) : Lab β :=
  ∑ w, factor v w • Y w

variable [DecidableEq β]

def state (l : ℝ) (B : (ι → Fin 3) → Lab β) : Full β ι :=
  l • (1 : Full β ι) + body B

/-- A finite presentation of the coefficients by unit Bloch directions. -/
def Presents (l : ℝ) (B : (ι → Fin 3) → Lab β) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (A C : κ → Lab β) (v : κ → ι → Fin 3 → ℝ),
    (∀ j, UnitBloch (v j)) ∧
    (∀ j, (A j + C j).PosSemidef) ∧ (∀ j, (A j - C j).PosSemidef) ∧
    (∑ j, A j) = l • (1 : Lab β) ∧
    ∀ w, B w = ∑ j, factor (v j) w • C j

end Bell.Gauge
