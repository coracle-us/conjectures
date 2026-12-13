import CutFour.ShortSets
import CutFour.Slater
import Mathlib.Tactic.FinCases

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

abbrev N := Fin 3
abbrev J := I 3
abbrev Big := Matrix J J ℂ
abbrev Small := Matrix N N ℂ

def slot (b : Bool) (j : N) : J := (b,j)
def base (X : Big) := X.submatrix (slot false) (slot false)
def cross (X : Big) := X.submatrix (slot false) (slot true)

/-- The dual only observes the first column and the diagonal in this block. -/
def Sparse (Z : Big) : Prop :=
  ∀ i j : N, i ≠ j → j ≠ 0 → Z (false,i) (true,j) = 0

def Contact (Z : Big) : Prop :=
  ∃ (s : ℂ) (u : N → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ Z *ᵥ phase s u = 0

theorem annihilate_range {T Z : Big} (hz : Z.IsHermitian) (ht : T.IsHermitian)
    (hc : T * Z = 0) {x : J → ℂ} (hx : x ∈ LinearMap.range T.mulVecLin) :
    Z *ᵥ x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have h : Z * T = 0 := by
    simpa only [Matrix.conjTranspose_mul, ht.eq, hz.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hc
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

theorem kernel_at_most_two {T : Big} (hr : 4 ≤ T.rank) :
    finrank ℂ (LinearMap.ker T.mulVecLin) ≤ 2 := by
  have h := T.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  unfold Matrix.rank at hr
  omega

theorem slack_at_most_two {T Z : Big} (hr : 4 ≤ T.rank) (hc : T * Z = 0) : Z.rank ≤ 2 := by
  have hk : LinearMap.range Z.mulVecLin ≤ LinearMap.ker T.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hc, Matrix.zero_mulVec]
  exact (Submodule.finrank_mono hk).trans (kernel_at_most_two hr)

/-- The cross block has determinant equal to the product of its diagonal. -/
theorem one_diagonal {Z : Big} (hs : Sparse Z) (hr : Z.rank ≤ 2) :
    Z (false,0) (true,0) = 0 ∨ Z (false,1) (true,1) = 0 ∨ Z (false,2) (true,2) = 0 := by
  have hz : (cross Z).det = 0 := by
    by_contra ne
    have he := Matrix.rank_of_det_ne_zero ne
    rw [Fintype.card_fin] at he
    have h : (cross Z).rank ≤ Z.rank := Matrix.rank_submatrix_le _ _ _
    omega
  rw [Matrix.det_fin_three] at hz
  simp only [cross, Matrix.submatrix_apply, slot,
    hs 0 1 (by decide) (by decide), hs 0 2 (by decide) (by decide),
    hs 1 2 (by decide) (by decide), hs 2 1 (by decide) (by decide),
    zero_mul, mul_zero, add_zero, sub_zero, mul_eq_zero] at hz
  tauto

end CutFour

