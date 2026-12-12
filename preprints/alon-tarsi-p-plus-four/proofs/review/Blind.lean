import Mathlib

/-!
Statement sheet. This file only defines objects and propositions.
It can be checked independently using Mathlib v4.34.0.
-/
set_option autoImplicit false
noncomputable section
open Classical
open scoped Nat
namespace Blind

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

def Latin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective fun i => L i j)

def sign {n : ℕ} {L : Square n} (h : Latin L) : ℤ :=
  (∏ i, ((Equiv.Perm.sign (Equiv.ofBijective (L i) (h.1 i)) : ℤˣ) : ℤ)) *
   ∏ j, ((Equiv.Perm.sign (Equiv.ofBijective (fun i => L i j) (h.2 j)) : ℤˣ) : ℤ)

def fixedDifference (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Square n // Latin L ∧ ∀ i, L i i = 0}, sign L.2.1

def AT (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Square n // Latin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j}, sign L.2.1

def Normalization : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], fixedDifference n = ((n-1)! : ℤ) * AT n

def FullConjecture : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], AT n ≠ 0

def FiveOrders : Prop :=
  AT 51 ≠ 0 ∧ AT 57 ≠ 0 ∧ AT 65 ≠ 0 ∧ AT 77 ≠ 0 ∧ AT 93 ≠ 0

def FiveResidues : Prop :=
  AT 51 ≡ 940 [ZMOD (47:ℤ)^2] ∧
  AT 57 ≡ 2332 [ZMOD (53:ℤ)^2] ∧
  AT 65 ≡ 732 [ZMOD (61:ℤ)^2] ∧
  AT 77 ≡ 3723 [ZMOD (73:ℤ)^2] ∧
  AT 93 ≡ 1780 [ZMOD (89:ℤ)^2]

end Blind
