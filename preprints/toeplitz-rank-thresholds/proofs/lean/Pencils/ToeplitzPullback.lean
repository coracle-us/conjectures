import Pencils.ToeplitzCongruence

/-!
An identity preimage supplies the inverse change of coordinates.
Congruence therefore preserves positive semidefiniteness and rank in both directions.
-/
noncomputable section
namespace Pencils.Cayley
open Matrix
open scoped ComplexOrder

variable {J : Type} [Fintype J]

theorem push_rank (P M : Matrix J J ℂ) : (push P M).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem push_pos (P : Matrix J J ℂ) {M : Matrix J J ℂ} (h : M.PosSemidef) :
    (push P M).PosSemidef := h.mul_mul_conjTranspose_same _

theorem push_inverse [DecidableEq J] {P Q : Matrix J J ℂ} (h : P * Q = 1) (M : Matrix J J ℂ) :
    push P (push Q M) = M := by
  rw [push_apply,push_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul,h,Matrix.conjTranspose_one,Matrix.mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

theorem inverse (m : ι → ℕ) : ∃ P : Mat m, P * change m = 1 := by
  obtain ⟨Y,_,hy⟩ := preimage (toeplitz_one m)
  rw [push_apply,Matrix.mul_assoc] at hy
  exact ⟨Y * (change m)ᴴ,mul_eq_one_comm.mp hy⟩

theorem pullback {T : Mat m} (ht : MatrixToeplitz m T) (hp : T.PosSemidef) :
    ∃ R : Matrix (Grid m) (Grid m) ℝ, R.PosSemidef ∧ MatrixHankel m R ∧ R.rank = T.rank ∧
      push (change m) (extend R) = T := by
  obtain ⟨M,hh,hm⟩ := preimage ht
  obtain ⟨P,hP⟩ := inverse m
  have he : push P T = M := by rw [← hm,push_inverse hP]
  have hk : M.PosSemidef := he ▸ push_pos P hp
  have hr : M.rank = T.rank := le_antisymm
    (by rw [← he]; exact push_rank _ _) (by rw [← hm]; exact push_rank _ _)
  obtain ⟨R,hR,hp',hh',hr'⟩ := real_form hh hk
  exact ⟨R,hp',hh',hr'.trans hr,by rw [hR,hm]⟩

end Pencils.Cayley
