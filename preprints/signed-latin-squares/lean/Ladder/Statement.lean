import Mathlib
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset
open scoped Nat

abbrev Board (m : ℕ) := Fin m × Fin m →₀ ℕ

def divided (r : ℕ) {m : ℕ} (D : Board m) : ℤ :=
  (∏ i, ∏ j, ((D (i,j))! : ℤ)) *
    ((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).det ^ r).coeff D

def partialSum (n : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range (j+1), n i

def multiple (r m : ℕ) (n : ℕ → ℕ) : ℕ :=
  ∏ j ∈ range m, (n j)! ^ (m-j) * ((r+j)! / (partialSum n j+j)!)

def Exact : Prop := ∀ r m : ℕ, 0 < m → ∀ c : ℤ,
  ((∀ D : Board m, c ∣ divided r D) ↔
    ∀ n : ℕ → ℕ, partialSum n m = r → c ∣ (multiple r m n : ℤ))

def packed (p m : ℕ) (n : ℕ → ℕ) : Prop :=
  n 0 = 0 ∧ ∀ a j : ℕ, 0 < j → j < m →
    (n (j+1) / p^a) % p ≠ 0 → (n j / p^a) % p = p-1

def PackedExact : Prop := ∀ r m p : ℕ, p.Prime → 0 < m → ∀ z : ℕ,
  ((∀ D : Board m, (p:ℤ)^z ∣ divided r D) ↔
    ∀ n : ℕ → ℕ, partialSum n m = r → packed p m n →
      (p:ℤ)^z ∣ (multiple r m n : ℤ))

end Ladder
