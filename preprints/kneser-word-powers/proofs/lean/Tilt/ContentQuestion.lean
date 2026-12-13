import Tilt.Statement
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


abbrev Bin (I : Type) := Word I 2

def any (r : ℕ) (x y : Bin I) : Prop := #(fiber y 1)=r ∧ align x y

instance (x y : Bin I) : Decidable (any r x y) := by unfold any; infer_instance

def move (r : ℕ) (F : Bin I → ℤ) (x : Bin I) : ℤ :=
  (-1:ℤ)^r * ∑ y, if any r x y then F y else 0

def walk (r : ℕ) (F : Bin I → ℤ) : ℕ → Bin I → ℤ
  | 0 => F
  | m+1 => move r (walk r F m)

def rung (D : ℤ) (t r m : ℕ) := ∀ (I : Type) [Fintype I] [DecidableEq I],
    Fintype.card I=t+2*r → ∀ (F : Bin I → ℤ) (x : Bin I), #(fiber x 1) = r →
    D ∣ walk r F (m+1) x - walk r F m x


def baseGcd (t r : ℕ) : ℕ := (Icc 1 r).gcd (fun j => (t+j).choose j)

def contentQuestion : Prop := ∀ t r m : ℕ, 0 < r → ∀ D : ℤ,
    (rung D t r m ↔ D ∣ (baseGcd t r : ℤ)^m)

def sandwichQuestion : Prop := ∀ a t m : ℕ, 2 ≤ a → 0 < t →
    (divides ((baseGcd t t : ℤ)^(m+2-a)) a t m ∧
    ∀ D : ℤ, divides D a t m → D ∣ (baseGcd t t : ℤ)^m)

def anyStepQuestion : Prop := ∀ p a t m : ℕ, Nat.Prime p → 2 ≤ a → 0 < t →
    (divides p a t m ↔ a ≤ m+1 ∧ ∃ s : ℕ, t+1=p^s)
end Tilt.Kneser

