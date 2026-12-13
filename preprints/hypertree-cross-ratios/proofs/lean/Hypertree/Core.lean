import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-! Finite incidence data and the inequalities for irreducible hypertrees. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


structure Triple (I : Type) where
  a : I
  b : I
  c : I
  deriving DecidableEq

variable {I T : Type} [DecidableEq I]

def Triple.vertices (t : Triple I) : Finset I := {t.a, t.b, t.c}

def covered (f : T → Triple I) (S : Finset T) : Finset I :=
  S.biUnion (fun t ↦ (f t).vertices)

def Twice (f : T → Triple I) : Prop :=
  ∀ i, ∃ t u, t ≠ u ∧ i ∈ (f t).vertices ∧ i ∈ (f u).vertices

structure Irreducible [Fintype I] [Fintype T] (f : T → Triple I) : Prop where
  count : Fintype.card I = Fintype.card T + 2
  triples : ∀ t, #(f t).vertices = 3
  twice : Twice f
  expand : ∀ S : Finset T, S.Nonempty → #S + 2 ≤ #(covered f S)
  proper : ∀ S : Finset T, 2 ≤ #S → #S ≤ Fintype.card I - 3 → #S + 3 ≤ #(covered f S)

lemma covered_univ [Fintype I] [Fintype T] {f : T → Triple I} (h : Twice f) :
    covered f univ = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨t, _, _, hi, _⟩ := h i
  exact mem_biUnion.mpr ⟨t, mem_univ t, hi⟩

lemma Irreducible.distinct [Fintype I] [Fintype T] [DecidableEq T]
    {f : T → Triple I} (h : Irreducible f) :
    Function.Injective (fun t ↦ (f t).vertices) := by
  intro t u e
  by_contra htu
  have hsize := h.expand {t, u} (by simp)
  simp [covered, htu, e, h.triples] at hsize

lemma Irreducible.of_proper [Fintype I] [Fintype T] {f : T → Triple I}
    (hc : Fintype.card I = Fintype.card T + 2)
    (ht : ∀ t, #(f t).vertices = 3) (hw : Twice f)
    (hs : ∀ S : Finset T, 2 ≤ #S → #S < Fintype.card T → #S + 3 ≤ #(covered f S)) :
    Irreducible f := by
  refine ⟨hc, ht, hw, ?_, fun S lo hi ↦ hs S lo (by omega)⟩
  intro S hS
  have hp := card_pos.mpr hS
  by_cases h1 : #S = 1
  · obtain ⟨t, rfl⟩ := card_eq_one.mp h1
    simp [covered, ht]
  rcases lt_or_eq_of_le (card_le_univ S) with h | h
  · have hu := hs S (by omega) h
    omega
  · rw [(card_eq_iff_eq_univ S).mp h, covered_univ hw, card_univ, card_univ, hc]

/-- One integer row whose kernel contains the constant and the coordinate columns. -/
def Triple.row (t : Triple I) (x v : I → ℤ) : ℤ :=
  (x t.b - x t.c) * v t.a + (x t.c - x t.a) * v t.b + (x t.a - x t.b) * v t.c

def Triple.diff (t : Triple I) (x : I → ℤ) : ℤ := x t.b - x t.a

/-- D is stored by columns. The second test compares slopes without division. -/
structure ExpansionCertificate [DecidableEq T] (f : T → Triple I) (x : I → ℤ)
    (D : T → I → ℤ) (N : ℤ) : Prop where
  nonzero : N ≠ 0
  dual : ∀ t k, (f t).row x (D k) = if t = k then N else 0
  slopes : ∀ k t u, t ≠ k → u ≠ k → t ≠ u →
    (f t).diff (D k) * (f u).diff x ≠ (f u).diff (D k) * (f t).diff x

end Hypertree
