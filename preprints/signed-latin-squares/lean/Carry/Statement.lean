import Mathlib
set_option autoImplicit false
noncomputable section
namespace Carry
open Finset
open scoped Nat

abbrev ArrayExp (m : ℕ) := Fin m × Fin m →₀ ℕ

def signed {m : ℕ} (r : ℕ) (M : ArrayExp m) : ℤ :=
  (∏ i, ∏ j, ((M (i,j))! : ℤ)) *
    ((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).det ^ r).coeff M

def denominator (r : ℕ) : ℤ := ∏ i ∈ range r, ((i)! : ℤ)

def weighted (m : ℕ) (S : Finset ℤ) : ℤ :=
  (∏ x ∈ S, x^m) * ∏ x ∈ S, ∏ y ∈ S with y < x, (x-y)

def FixedDivisor : Prop :=
  ∀ r m : ℕ, 0 < m → ∀ c : ℤ,
    ((∀ M : ArrayExp m, c ∣ signed r M) ↔
     ∀ S : Finset ℤ, S.card = r → c * denominator r ∣ weighted m S)


def sharp (p r m z : ℕ) : Prop :=
    (∀ M : ArrayExp m, (p:ℤ)^z ∣ signed r M) ∧
      ∃ M : ArrayExp m, ¬ (p:ℤ)^(z+1) ∣ signed r M

def factSum (p u : ℕ) := ∑ i ∈ range u, padicValNat p (i)!
def heap (p u : ℕ) := ∑ i ∈ range u, (i/(p-1) + padicValNat p (i/(p-1))!)

def Wide : Prop :=
  ∀ p r m : ℕ, p.Prime → 0 < m →
    (∀ i < r/p, i/(p-1) + padicValNat p (i/(p-1))! ≤ m) →
    ∀ z : ℕ, ((∀ M : ArrayExp m, (p:ℤ)^z ∣ signed r M) ↔
      ∀ x ≤ r/p, z + factSum p r ≤ heap p (r-x) + m*x + x.choose 2 + heap p x)

end Carry
