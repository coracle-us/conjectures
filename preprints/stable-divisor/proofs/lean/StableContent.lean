import Mathlib

/-!
Statement sheet, independent of all proof modules. Arithmetic is natural
unless marked otherwise. Subtraction on naturals is truncated at zero.
-/

set_option autoImplicit false
open Finset
open scoped Nat
noncomputable section
namespace StableContent

abbrev Table (m : ℕ) := Fin m × Fin m →₀ ℕ

def Balanced {m : ℕ} (r : ℕ) (D : Table m) : Prop :=
  (∀ i, ∑ j, D (i,j) = r) ∧ (∀ j, ∑ i, D (i,j) = r)

def Entry {m : ℕ} (r : ℕ) (D : Table m) : ℤ :=
  (∏ i, ∏ j, ((D (i,j))! : ℤ)) *
    ((Matrix.mvPolynomialX (Fin m) (Fin m) ℤ).det ^ r).coeff D

def Common (p r m h : ℕ) : Prop :=
  ∀ D : Table m, (p : ℤ)^h ∣ Entry r D

def Cost (p r k : ℕ) := ∑ j ∈ range k, padicValNat p (r+j)

def Mu (p r k : ℕ) :=
  ∑ h ∈ Ico 1 (r+1), ((r+k-1)/p^h - (k-1))

def U (p r : ℕ) := ∑ i ∈ range r, Cost p (i+1) (i/(p-1))

def Recurrence : Prop :=
  ∀ p r m a b c d : ℕ, p.Prime →
    Common p (r+1) m a → Common p r m b → Common p r (m+1) c →
    (∀ k : ℕ, 0 < k → k ≤ m → d ≤ Mu p (r+1) k + max a (b+Cost p (r+1) k)) →
    d ≤ Cost p (r+1) (m+1) + c →
    Common p (r+1) (m+1) d

def Progress : Prop :=
  ∀ p r m : ℕ, p.Prime → 0 < m →
    Common p r m (min (U p r) (padicValNat p (r !) + (m-1)))

def Sharp : Prop :=
  ∀ p r m : ℕ, p.Prime → 0 < m →
    ∃ D : Table m, Balanced r D ∧ ¬ (p : ℤ) ^ (U p r + 1) ∣ Entry r D

def Threshold : Prop :=
  ∀ p r m : ℕ, p.Prime → (r-1)^2 < m → Common p r m (U p r)

def Ceiling : Prop :=
  (∀ p r : ℕ, p.Prime → U p r ≤ r.choose 2) ∧
  (∀ r : ℕ, U 2 r = r.choose 2)

def W (p i : ℕ) := i + padicValNat p (i/(p-1))!

def Linear : Prop :=
  ∀ p r m : ℕ, p.Prime →
    Common p r m (U p r - ∑ i ∈ range r, (W p i - m))

def Necessary : Prop :=
  ∀ p r m : ℕ, p.Prime → 0 < r → 0 < m → Common p r m (U p r) →
    let a := (r-1)/(p-1)
    a + padicValNat p (a !) ≤ m

def First : Prop :=
  ∀ r m : ℕ, 0 < r → 0 < m →
    ((∀ p : ℕ, p.Prime → Common p r m (U p r)) ↔
      (r-1) + padicValNat 2 (r-1)! ≤ m)

def Result : Prop :=
  Recurrence ∧ Progress ∧ Sharp ∧ Threshold ∧ Ceiling ∧ Linear ∧ Necessary ∧ First
end StableContent
end
