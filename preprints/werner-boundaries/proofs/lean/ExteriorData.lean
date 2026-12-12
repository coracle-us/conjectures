import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuits and alternating outputs

The estimates use only unit singleton inputs, column operations on
alternating outputs, a bound on the full tensor norm and contractions of
the first output factor. All these properties are stated before the
circuit estimates so their roles can be inspected separately.
-/
noncomputable section
open Finset
namespace WBBoundary

variable {α E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure Circuits (α : Type*) (r : ℕ) (C : ℝ) where
  coeff : Finset α → α → ℂ
  order : 1 ≤ r
  size : 1 ≤ C
  lower : ∀ U : Finset α, U.card = r + 1 → ∀ i ∈ U, 1 ≤ ‖coeff U i‖
  upper : ∀ U : Finset α, U.card = r + 1 → ∀ i ∈ U, ‖coeff U i‖ ≤ C

def signal [Fintype α] (y : α → Y) : ℝ := ∑ i, ‖y i‖ ^ 2

def defect [Fintype α] {r : ℕ} {C : ℝ} (c : Circuits α r C) (y : α → Y) : ℝ :=
  ‖∑ i, y i‖ ^ 2 + ∑ U ∈ powersetCard (r+1) (univ : Finset α),
    ‖∑ i ∈ U, c.coeff U i • y i‖ ^ 2

structure Outputs [DecidableEq α] (U : Finset α) (x : α → E) (y : α → Y) (h : ℝ) where
  unit : ∀ i ∈ U, ‖x i‖ = 1
  nonneg : 0 ≤ h
  F : α → (α → E) → Y
  eval : ∀ j, F j x = y j
  bound : ∀ j v, ‖F j v‖ ≤ h * ∏ i ∈ U, ‖v i‖
  shift : ∀ j i k, i ∈ U → k ∈ U → i ≠ j → k ≠ j → i ≠ k → ∀ (v : α → E) (a : ℂ),
    F j (Function.update v i (v i + a • v k)) = F j v
  contraction : ∀ i ∈ U, ∃ f : Y →ₗ[ℂ] E, (∀ z, ‖f z‖ ≤ ‖z‖) ∧
    f (y i) = (‖y i‖ : ℂ) • x i ∧ ∀ k ∈ U, ∃ a : ℂ, f (y k) = a • x k

/-- Length of a residual obtained using a specified set of columns. -/
def Residual (x : α → E) (i : α) (S : Finset α) (d : ℝ) : Prop :=
  ∃ a : α → ℂ, d = ‖x i + ∑ k ∈ S, a k • x k‖

variable {r : ℕ} {C h : ℝ} {x : α → E} {y : α → Y} {U : Finset α}

theorem Residual.nonneg {i : α} {S : Finset α} {d : ℝ} (hd : Residual x i S d) :
    0 ≤ d := by obtain ⟨a,rfl⟩ := hd; exact norm_nonneg _

omit [NormedSpace ℂ Y] in
theorem signal_nonneg [Fintype α] (y : α → Y) : 0 ≤ signal y :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem defect_nonneg [Fintype α] (c : Circuits α r C) (y : α → Y) : 0 ≤ defect c y :=
  add_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem Circuits.estimate [Fintype α] (c : Circuits α r C) (y : α → Y)
    (hU : U.card = r+1) :
    ‖∑ i ∈ U, c.coeff U i • y i‖ ≤ Real.sqrt (defect c y) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  exact single_le_sum (f := fun S => ‖∑ i ∈ S, c.coeff S i • y i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_powersetCard.mpr ⟨subset_univ _, hU⟩)

theorem Outputs.norm_le [DecidableEq α] (o : Outputs U x y h) (j : α) :
    ‖y j‖ ≤ h := by
  have e := o.bound j x
  rw [o.eval, prod_eq_one o.unit, mul_one] at e
  exact e

end WBBoundary
