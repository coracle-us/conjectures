import CutFour.DisksFrame

/-! # The four-cycle reduces to two triples meeting on their first two rows -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def tri₁ (C : Out) (z : ℂ) := triple (A C) (E C) (B C) (g C) (h C) z
def tri₂ (C : Out) (z : ℂ) := triple (A C) (E C) (D₀ C) (k C) (l C) z

private def r : Fin 3 → Fin 4 := ![0,1,2]
private def s : Fin 3 → Fin 4 := ![0,1,3]

private theorem ir : Function.Injective r := by unfold Function.Injective; decide
private theorem is' : Function.Injective s := by unfold Function.Injective; decide

private theorem frag₁ (C : Out) (z w : ℂ) :
    (cycle C z w).submatrix r r = tri₁ C z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem frag₂ (C : Out) (z w : ℂ) :
    (cycle C z w).submatrix s s = tri₂ C z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem compatible (C : Out) (z : ℂ) (i j m n : Fin 3)
    (hi : r i = s m) (hj : r j = s n) : tri₁ C z i j = tri₂ C z m n := by
  rw [← frag₁ C z 0,← frag₂ C z 0,Matrix.submatrix_apply,Matrix.submatrix_apply,hi,hj]

private theorem rebuild {W C : Out} {z : ℂ} (hh : W.IsHermitian)
    (hr : W.submatrix r r = tri₁ C z) (hs : W.submatrix s s = tri₂ C z) :
    W = cycle C z (W 2 3) := by
  have h₁ (i j) : W (r i) (r j) = tri₁ C z i j :=
    congrArg (fun M : Sq 3 ↦ M i j) hr
  have h₂ (i j) : W (s i) (s j) = tri₂ C z i j :=
    congrArg (fun M : Sq 3 ↦ M i j) hs
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₁ 0 0
  · exact h₁ 0 1
  · exact h₁ 0 2
  · exact h₂ 0 2
  · exact h₁ 1 0
  · exact h₁ 1 1
  · exact h₁ 1 2
  · exact h₂ 1 2
  · exact h₁ 2 0
  · exact h₁ 2 1
  · exact h₁ 2 2
  · rfl
  · exact h₂ 2 0
  · exact h₂ 2 1
  · exact (hh.apply 3 2).symm
  · exact h₂ 2 2

theorem cycle_iff (C : Out) (z : ℂ) :
    (∃ w, (cycle C z w).PosSemidef) ↔ (tri₁ C z).PosSemidef ∧ (tri₂ C z).PosSemidef := by
  constructor
  · rintro ⟨w,hp⟩
    rw [← frag₁ C z w,← frag₂ C z w]
    exact ⟨hp.submatrix _,hp.submatrix _⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨W,hw,hr,hs⟩ := glue ir is' hp hq (compatible C z)
    exact ⟨W 2 3,by rw [← rebuild hw.isHermitian hr hs]; exact hw⟩

theorem cycle_pd_iff (C : Out) (z : ℂ) :
    (∃ w, (cycle C z w).PosDef) ↔ (tri₁ C z).PosDef ∧ (tri₂ C z).PosDef := by
  constructor
  · rintro ⟨w,hp⟩
    rw [← frag₁ C z w,← frag₂ C z w]
    exact ⟨hp.submatrix ir,hp.submatrix is'⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨W,hw,hr,hs⟩ := glue_pd ir is' hp hq (compatible C z)
    exact ⟨W 2 3,by rw [← rebuild hw.isHermitian hr hs]; exact hw⟩

end
end CutDisks
