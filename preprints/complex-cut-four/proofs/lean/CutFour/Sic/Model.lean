import CutFour.Noise.Model
import Mathlib.Tactic.FinCases

/-! # The four-label tetrahedral line -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

def H : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -I, I, 1; I, 0, -I, 1; -I, I, 0, 1; 1, 1, 1, 0]

def M (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := 1 + r • H

def rad : ℝ := 1 / Real.sqrt 3

theorem rad_pos : 0 < rad := by unfold rad; positivity

theorem rad_sq : rad ^ 2 = 1 / 3 := by
  rw [rad, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]

theorem H_hermitian : H.IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.conjTranspose_apply]

theorem H_square : H ^ 2 = (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply,
      Complex.real_smul, Complex.I_mul_I] <;> ring

theorem M_diag (r : ℝ) (i : Fin 4) : M r i i = 1 := by
  fin_cases i <;> simp [M, H]

theorem M_hermitian (r : ℝ) : (M r).IsHermitian :=
  Matrix.isHermitian_one.add (H_hermitian.smul (by exact star_trivial r))

end CutSic
