import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The index h may range over any type. Values outside the displayed box
are arbitrary. No symmetry, commutation, or positivity is assumed.
-/
noncomputable section
namespace Pencils

variable {H J : Type*} [AddCommGroup H] [Module ℝ H]

def box (g : ℕ → ℕ → J → H) (a b : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ {v | ∃ (p q : ℕ) (h : J), p < a ∧ q < b ∧ g p q h = v}

variable [FiniteDimensional ℝ H]

def TwoShiftBound (H J : Type*) [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] : Prop :=
  ∀ {a b : ℕ}, 2 ≤ a → 1 ≤ b → ∀ (A B : Module.End ℝ H) (g : ℕ → ℕ → J → H),
    (∀ p q h, p < a → q ≤ b → A (g p q h) = g (p+1) q h) →
    (∀ p q h, p ≤ a → q < b → B (g p q h) = g p (q+1) h) →
    Module.finrank ℝ (box g a b) + 2 ≤ Module.finrank ℝ (box g (a+1) b) →
    Module.finrank ℝ (box g a b) + 2 ≤ Module.finrank ℝ (box g a (b+1)) →
    2*(a+b)-2 ≤ Module.finrank ℝ H

end Pencils
