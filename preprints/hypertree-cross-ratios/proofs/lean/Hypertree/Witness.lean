import Hypertree.Expansion
import Hypertree.Monomial

/-! The two rational projections of the 17 columns. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


namespace Block17

def X : Fin 17 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def Y : Fin 17 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1, -1, 0, 0, 0, 0, 1, 1, 1, 1]
def Z : Fin 17 → ℤ := ![0, 1, 1, -1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1]
def W : Fin 17 → ℤ := ![1, 0, 1, -1, -1, 0, -1, 0, 1, 0, 1, 0, 1, -1, 0, 0, 1]

/-- The second coordinate has been multiplied by 12 to make it integral.
Only h = 3 and h = 4 are used. -/
def raw (h : ℤ) (i : Fin 17) : ℤ × ℤ :=
  (h * Y i - 2 * Z i - 4 * W i, -12 * X i - (12 / h) * (4 * Z i + 2 * W i))

def projection (h : ℤ) (i : Fin 17) : ℂ × ℂ :=
  ((raw h i).1, ((raw h i).2 : ℂ) / 12)

def minor (h : ℤ) (i j : Fin 17) : ℤ :=
  (raw h i).1 * (raw h j).2 - (raw h i).2 * (raw h j).1

theorem wedge_projection (h : ℤ) (i j : Fin 17) :
    wedge (projection h i) (projection h j) = (minor h i j : ℂ) / 12 := by
  simp [wedge, projection, minor]
  ring

theorem full (h : ℤ) (hh : h = 3 ∨ h = 4) :
    ∀ i j : Fin 17, i ≠ j → minor h i j ≠ 0 := by
  rcases hh with rfl | rfl <;> decide +kernel

theorem vertices_nonzero (h : ℤ) (hh : h = 3 ∨ h = 4) (i : Fin 17) :
    projection h i ≠ 0 := by
  obtain ⟨j, hji⟩ := exists_ne i
  intro e
  have hm : (minor h i j : ℂ) ≠ 0 := by exact_mod_cast full h hh i j (Ne.symm hji)
  apply div_ne_zero hm (show (12 : ℂ) ≠ 0 by norm_num)
  rw [← wedge_projection, e]
  simp [wedge]

def candidate (h : ℤ) (hh : h = 3 ∨ h = 4) : Configuration (Fin 17) where
  col := projection h
  nonzero := vertices_nonzero h hh
  separate i j hij := by
    rw [wedge_projection]
    exact div_ne_zero (by exact_mod_cast full h hh i j hij) (by norm_num)

theorem candidate_rational (h : ℤ) (hh : h = 3 ∨ h = 4) : (candidate h hh).rational := by
  intro i
  refine ⟨(raw h i).1, ((raw h i).2 : ℚ) / 12, ?_⟩
  simp [candidate, projection]

def P := candidate 3 (Or.inl rfl)
def Q := candidate 4 (Or.inr rfl)

theorem br_P (i j : Fin 17) : br P i j = (minor 3 i j : ℂ) / 12 := wedge_projection 3 i j
theorem br_Q (i j : Fin 17) : br Q i j = (minor 4 i j : ℂ) / 12 := wedge_projection 4 i j

theorem edge_minors : ∀ t i j, i ∈ (triples t).vertices → j ∈ (triples t).vertices →
    minor 3 i j = minor 4 i j := by
  decide +kernel

theorem same : SameEdges triples P Q := by
  rintro ⟨i, j, _, t, hi, hj⟩
  exact (br_P i j).trans ((congrArg (fun x : ℤ ↦ (x : ℂ) / 12) (edge_minors t i j hi hj)).trans
    (br_Q i j).symm)

theorem cross_P : cross P 0 1 2 3 = 3 / 4 := by
  have h : minor 3 0 1 = 48 ∧ minor 3 2 3 = 72 ∧ minor 3 0 2 = 48 ∧ minor 3 1 3 = 96 := by
    decide +kernel
  norm_num [cross, br_P, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem cross_Q : cross Q 0 1 2 3 = 6 / 7 := by
  have h : minor 4 0 1 = 36 ∧ minor 4 2 3 = 72 ∧ minor 4 0 2 = 36 ∧ minor 4 1 3 = 84 := by
    decide +kernel
  norm_num [cross, br_Q, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem mismatch : cross P 0 1 2 3 ≠ cross Q 0 1 2 3 := by
  rw [cross_P, cross_Q]
  norm_num

theorem distinct_points : point P ≠ point Q := point_ne_of_cross mismatch

theorem all_balanced : phi triples (point P) = phi triples (point Q) := same.image

theorem noninjective : ¬Function.Injective (phi triples) :=
  noninjective_of_cross same mismatch

theorem counterexample :
    Irreducible triples ∧ P.rational ∧ Q.rational ∧
    (∀ i j, i ≠ j → br P i j ≠ 0 ∧ br Q i j ≠ 0) ∧ SameEdges triples P Q ∧
    cross P 0 1 2 3 ≠ cross Q 0 1 2 3 ∧ point P ≠ point Q ∧
    phi triples (point P) = phi triples (point Q) ∧ ¬Function.Injective (phi triples) :=
  ⟨irreducible, candidate_rational 3 _, candidate_rational 4 _,
   fun _ _ h ↦ ⟨br_ne _ h, br_ne _ h⟩, same, mismatch, distinct_points, all_balanced,
   noninjective⟩

end Block17

end Hypertree
