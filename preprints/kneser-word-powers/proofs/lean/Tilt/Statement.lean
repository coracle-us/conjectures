import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
set_option autoImplicit false
noncomputable section
namespace Tilt
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p : ℕ}


abbrev Word (I : Type) (a : ℕ) := I → Fin a
def fiber (x : Word I a) (i : Fin a) := univ.filter fun s => x s = i

def valid (t : ℕ) (x : Word I a) : Prop := ∀ i, (fiber x i).card=(a-i.val)*t

def align (x y : Word I a) : Prop := ∀ s, (x s).val=0 ∨ (x s).val=(y s).val+1

def follow (t : ℕ) (x y : Word I a) := valid t y ∧ align x y

instance (x : Word I a) : Decidable (valid t x) := by unfold valid; infer_instance
instance (x y : Word I a) : Decidable (align x y) := by unfold align; infer_instance
instance (x y : Word I a) : Decidable (follow t x y) := by unfold follow; infer_instance

def sign (a t : ℕ) : ℤ := (-1 : ℤ)^(t * a.choose 2)

def trans (t : ℕ) (F : Word I a → ℤ) (x : Word I a) : ℤ :=
  sign a t * ∑ y, if follow t x y then F y else 0

def run (t : ℕ) (F : Word I a → ℤ) : ℕ → Word I a → ℤ
  | 0 => F
  | m+1 => trans t (run t F m)

/-- Every entry of the difference of consecutive signed word powers is a multiple of D. -/
def divides (D : ℤ) (a t m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Word I a → ℤ)
    (x : Word I a), valid t x → D ∣ run t F (m+1) x - run t F m x

def rate (p a t : ℕ) : Prop := ∀ m, divides ((p:ℤ)^(m+2-a)) a t m
def converges (p a t : ℕ) : Prop := ∀ d : ℕ, ∃ m, divides ((p:ℤ)^d) a t m

def rateQuestion : Prop := ∀ p a t : ℕ, Nat.Prime p → 2 ≤ a → 1 ≤ t →
    ((∃ s : ℕ, t+1=p^s) ↔ rate p a t)

def limitQuestion : Prop := ∀ p a t : ℕ, Nat.Prime p → 2 ≤ a → 1 ≤ t →
    ((∃ s : ℕ, t+1=p^s) ↔ converges p a t)

def firstQuestion : Prop := ∀ p a t m : ℕ, Nat.Prime p → 1 ≤ a → 1 ≤ t →
    (∃ s : ℕ, t+1=p^s) → (divides p a t m ↔ a ≤ m+1)
end Tilt
