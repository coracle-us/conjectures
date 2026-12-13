import CutFour.ShortModel
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases

/-! # An explicit six-row paired lifting with a nonsingular projection -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

abbrev Six := Matrix (I 3) (I 3) ℂ
abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

/-- The four coordinate rows and two remaining rows, in paired order. -/
def H : Matrix (I 3) (Fin 4) ℂ :=
  Matrix.of fun p ↦
    if p.1 then
      ![![0,0,2,0], ![0,0,0,2], ![-Complex.I,1,1,1]] p.2
    else
      ![![2,0,0,0], ![0,2,0,0], ![1,1,-Complex.I,-1]] p.2

def A : Matrix (I 3) (Fin 4) ℂ := (1 / 2 : ℝ) • H

def T : Six := A * Aᴴ

theorem T_formula : T = (1 / 4 : ℝ) • (H * Hᴴ) := by
  rw [T, A, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  norm_num

theorem T_psd : T.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A

private theorem T_diag (p : I 3) : T p p = 1 := by
  rcases p with ⟨d,i⟩
  cases d <;> fin_cases i <;>
    norm_num [T_formula, Matrix.mul_apply, H, Fin.sum_univ_four, Complex.star_def,
      Complex.real_smul, Complex.I_mul_I, Complex.conj_ofNat, Matrix.cons_val_two,
      Matrix.cons_val_three]

private theorem T_blocks (i j : Fin 3) : T (false,i) (false,j) = T (true,i) (true,j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [T_formula, Matrix.mul_apply, H, Fin.sum_univ_four, Complex.star_def,
      Complex.real_smul, Complex.I_mul_I, Complex.conj_ofNat, Matrix.cons_val_two,
      Matrix.cons_val_three]

theorem T_cross (i : Fin 3) : T (false,i) (true,i) = 0 := by
  fin_cases i <;>
    norm_num [T_formula, Matrix.mul_apply, H, Fin.sum_univ_four, Complex.star_def,
      Complex.real_smul, Complex.I_mul_I, Complex.conj_ofNat, Matrix.cons_val_two,
      Matrix.cons_val_three]

theorem T_paired : Paired T :=
  ⟨T_diag, T_blocks, fun i j ↦ (T_cross i).trans (T_cross j).symm⟩

theorem T_feasible : T ∈ {M : Six | M.PosSemidef ∧ Paired M} := ⟨T_psd, T_paired⟩

/-- The four labels kept by the projection. -/
def pick : Fin 4 → I 3 := ![(false,0),(false,1),(false,2),(true,0)]

def projection : Four := T.submatrix pick pick

private def inverseRows : Four :=
  !![1,0,0,0; 0,1,0,0; 0,0,0,1; 1,1,-2,-Complex.I]

private theorem inverseRows_mul : inverseRows * A.submatrix pick id = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [inverseRows, pick, H, A, Matrix.one_apply, Matrix.cons_val_two,
      Matrix.cons_val_three, Complex.real_smul]
  ring

theorem projection_rank : projection.rank = 4 := by
  have he : projection = A.submatrix pick id * (A.submatrix pick id)ᴴ := by
    rw [projection, T, Matrix.submatrix_mul A Aᴴ pick id pick Function.bijective_id,
      Matrix.conjTranspose_submatrix]
  rw [he, Matrix.rank_self_mul_conjTranspose]
  refine le_antisymm (Matrix.rank_le_width _) ?_
  have h := Matrix.rank_mul_le_right inverseRows (A.submatrix pick id)
  rw [inverseRows_mul, Matrix.rank_one, Fintype.card_fin] at h
  exact h

theorem T_rank : T.rank = 4 := by
  refine le_antisymm ?_ (projection_rank.ge.trans (Matrix.rank_submatrix_le T pick pick))
  rw [T, Matrix.rank_self_mul_conjTranspose]
  simpa using Matrix.rank_le_card_width A

end
end CutExample
