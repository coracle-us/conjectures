import Mathlib
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset
open scoped Nat

abbrev Table (m : ℕ) := Fin m × Fin m →₀ ℕ

def entry {m : ℕ} (r : ℕ) (D : Table m) : ℤ :=
  (∏ i, ∏ j, ((D (i,j))! : ℤ)) *
    ((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).det ^ r).coeff D

def common (p r m a : ℕ) : Prop := ∀ D : Table m, (p:ℤ)^a ∣ entry r D

def U (p r : ℕ) := ∑ i ∈ range r, ∑ j ∈ range (i/(p-1)), padicValNat p (i+1+j)
def W (p i : ℕ) := i/(p-1) + padicValNat p (i/(p-1))!
def loss (p r m : ℕ) := ∑ i ∈ range r, (W p i - m)

def Lower : Prop := ∀ p r m, p.Prime → common p r m (U p r - loss p r m)

def ExactOnset : Prop :=
  ∀ p r m, p.Prime → 0 < r → 0 < m →
    ((common p r m (U p r) ↔ W p (r-1) ≤ m) ∧
       ¬ common p r m (U p r + 1))

/-- The test in one step, independent of the form of U or W. -/
def Step : Prop :=
  ∀ p r m a b d k z : ℕ, p.Prime →
    common p (r+1) m a → common p r (m+1) b →
    z ≤ a+d+1 → z ≤ b + ∑ j ∈ range (k+1), padicValNat p (r+1+j) →
    k*(p-1) + p*d < r+1 → common p (r+1) (m+1) z
end Onset
