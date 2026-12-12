import WBCollective
import Mathlib.Data.Fin.VecNotation

/-!
# Local polarization with four phases

The local list contains eₐ + z e_b for all ordered pairs, including
coincident indices. Its first Fourier coefficient extracts the matrix
unit Eₐᵦ. The unweighted list sums to a scalar multiple of the identity.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WBBoundary.Lift.Polar
noncomputable section
open WBDispersion WBDispersion.Permutations WBBoundary.Physical
open Finset
open scoped ComplexConjugate

def root : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem root_norm (t : Fin 4) : ‖root t‖ = 1 := by
  fin_cases t <;> simp [root]

theorem coefficient (A B C D : ℂ) :
    (∑ t : Fin 4, root t * ((A + root t * B) * (C + conj (root t) * D))) = 4 * A * D := by
  simp [Fin.sum_univ_four, root]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem average (A B C D : ℂ) :
    (∑ t : Fin 4, (A + root t * B) * (C + conj (root t) * D)) = 4 * (A * C + B * D) := by
  simp [Fin.sum_univ_four, root]
  ring_nf
  simp [Complex.I_sq]
  ring

variable {β : Type} [DecidableEq β]

def unit (i a : β) : ℂ := if i = a then 1 else 0

def ket (a b : β) (t : Fin 4) (i : β) := unit i a + root t * unit i b

def entry (a b : β) (t : Fin 4) (i j : β) := ket a b t i * conj (ket a b t j)

theorem unit_conj (i a : β) : conj (unit i a) = unit i a := by
  by_cases he : i = a <;> simp [unit, he]

theorem extract (a b i j : β) :
    (∑ t, root t * entry a b t i j) = if i = a ∧ j = b then 4 else 0 := by
  simp only [entry, ket, map_add, map_mul, unit_conj, coefficient]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [unit, hi, hj]

variable [Fintype β]

theorem unit_diag (i j : β) :
    (∑ a, unit i a * unit j a) = if i = j then 1 else 0 := by
  rw [Fintype.sum_eq_single i (fun a h => by simp [unit, Ne.symm h])]
  by_cases he : i = j
  · subst j
    simp [unit]
  · simp [unit, he, Ne.symm he]

theorem total (i j : β) :
    (∑ a, ∑ b, ∑ t, entry a b t i j) = if i = j then 8 * (Fintype.card β:ℂ) else 0 := by
  simp only [entry, ket, map_add, map_mul, unit_conj, average]
  simp only [← mul_sum, sum_add_distrib, unit_diag, sum_const, card_univ, 
    nsmul_eq_mul]
  rw [Fintype.sum_eq_single i (fun a h => by simp [unit, Ne.symm h])]
  by_cases he : i = j
  · subst j
    simp [unit]
    ring
  · simp [unit, he, Ne.symm he]

end
end WBBoundary.Lift.Polar
