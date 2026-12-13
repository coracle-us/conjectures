import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! # Sequences killed by a forward difference -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

def diff (p : ℕ → ℂ) : ℕ → ℂ := fun j ↦ p (j+1) - p j

def Low : ℕ → (ℕ → ℂ) → Prop
  | 0, p => ∀ j, p j = 0
  | m+1, p => Low m (diff p)

lemma zero_low (m : ℕ) : Low m 0 := by
  induction m with
  | zero => exact fun j ↦ rfl
  | succ m ih => simpa [Low, show diff 0 = 0 by ext; simp [diff]] using ih

lemma Low.up (h : Low m p) : Low (m+1) p := by
  induction m generalizing p with
  | zero =>
    rw [Low] at h
    exact fun j ↦ by simp [diff,h]
  | succ m ih => exact ih (p := diff p) h

lemma Low.mono (h : Low m p) (hmn : m ≤ n) : Low n p := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.up

lemma Low.add (hp : Low m p) (hq : Low m q) : Low m (p+q) := by
  induction m generalizing p q with
  | zero =>
    rw [Low] at *
    exact fun j ↦ by simp [hp j,hq j]
  | succ m ih =>
    rw [Low] at *
    rw [show diff (p+q) = diff p + diff q by ext; simp [diff]; ring]
    exact ih hp hq

lemma Low.sub (hp : Low m p) (hq : Low m q) : Low m (p-q) := by
  induction m generalizing p q with
  | zero =>
    rw [Low] at *
    exact fun j ↦ by simp [hp j,hq j]
  | succ m ih =>
    rw [Low] at *
    rw [show diff (p-q) = diff p - diff q by ext; simp [diff]; ring]
    exact ih hp hq

lemma Low.scale (hp : Low m p) (c : ℂ) : Low m (c • p) := by
  induction m generalizing p with
  | zero =>
    rw [Low] at *
    exact fun j ↦ by simp [hp j]
  | succ m ih =>
    rw [Low] at *
    rw [show diff (c • p) = c • diff p by ext; simp [diff,mul_sub]]
    exact ih hp

lemma Low.shift (hp : Low m p) (a : ℕ) : Low m (fun j ↦ p (a+j)) := by
  induction m generalizing p with
  | zero =>
    rw [Low] at hp
    exact fun j ↦ hp (a+j)
  | succ m ih =>
    rw [Low] at *
    convert ih hp using 1
    ext j; simp [diff,add_assoc]

lemma Low.bar (hp : Low m p) : Low m (fun j ↦ conj (p j)) := by
  induction m generalizing p with
  | zero =>
    rw [Low] at hp
    exact fun j ↦ by simp [hp]
  | succ m ih =>
    rw [Low] at *
    convert ih hp using 1
    ext j; simp [diff]

lemma low_choose (k : ℕ) : Low (k+1) (fun j ↦ (j.choose k : ℂ)) := by
  induction k with
  | zero => exact fun j ↦ by simp [diff]
  | succ k ih =>
    rw [Low]
    convert ih using 1
    ext j
    simp [diff,Nat.choose_succ_succ]

def back (p : ℕ → ℂ) : ℕ → ℂ := fun j ↦ j * (p j - p (j-1))
def front (z : ℂ) (p : ℕ → ℂ) : ℕ → ℂ := fun j ↦ (j-z) * diff p j

lemma Low.back_drop (hp : Low (m+1) p) : Low m (back p - (m:ℂ) • p) := by
  induction m generalizing p with
  | zero =>
    rw [Low,Low] at hp
    intro j
    cases j with
    | zero => simp [back]
    | succ j =>
      have h : p (j+1) - p j = 0 := hp j
      simp [back,h]
  | succ m ih =>
    rw [Low]
    rw [show diff (back p - ((m+1:ℕ):ℂ) • p) = back (diff p) - (m:ℂ) • diff p by
      ext j
      cases j <;> simp [back,diff] <;> ring]
    exact ih (p := diff p) hp

lemma Low.front_drop (hp : Low (m+1) p) (z : ℂ) :
    Low m (front z p - (m:ℂ) • p) := by
  induction m generalizing p z with
  | zero =>
    rw [Low,Low] at hp
    intro j
    simp [front,hp]
  | succ m ih =>
    rw [Low]
    rw [show diff (front z p - ((m+1:ℕ):ℂ) • p) =
        front (z-1) (diff p) - (m:ℂ) • diff p by
      ext j; simp [front,diff]; ring]
    exact ih (p := diff p) hp (z-1)

end PhaseOne
