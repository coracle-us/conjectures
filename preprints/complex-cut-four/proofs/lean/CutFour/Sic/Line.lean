import CutFour.Sic.Model
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Exact certificates on the tetrahedral line -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

private theorem square_direction :
    (rad • H) * (rad • H) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← sq, H_square, smul_smul, smul_smul,
    ← sq, rad_sq]
  norm_num

theorem M_tight : M rad * M rad = M rad + M rad := by
  rw [M, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, square_direction]
  abel

theorem M_psd : (M rad).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (M rad)
  rw [(M_hermitian rad).eq, M_tight] at h
  have h' := h.smul (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← two_smul ℝ, smul_smul] at h'
  norm_num at h'
  exact h'

private theorem rank_lower (s : ℝ) (hs : s ^ 2 = 1/3) : 2 ≤ (M s).rank := by
  have h : ((M s).submatrix ![0, 3] ![0, 3]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change M s 0 0 * M s 3 3 - M s 0 3 * M s 3 0 ≠ 0
    rw [M_diag, M_diag]
    simp +decide [M, H, Complex.real_smul]
    rw [← sq, ← Complex.ofReal_pow, hs]
    norm_num
  have hle := (M s).rank_submatrix_le ![0, 3] ![0, 3]
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hle
  exact hle

theorem M_rank : (M rad).rank = 2 := by
  have h : M rad * M (-rad) = 0 := by
    rw [M, M, neg_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_neg, square_direction]
    abel
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  rw [Fintype.card_fin] at hle
  have h1 := rank_lower rad rad_sq
  have h2 := rank_lower (-rad) (by rw [neg_sq, rad_sq])
  omega

/-- Every off-diagonal entry has the same squared modulus. -/
theorem M_norm (r : ℝ) (i j : Fin 4) (hij : i ≠ j) : ‖M r i j‖ ^ 2 = r ^ 2 := by
  have h : ‖H i j‖ = 1 := by
    fin_cases i <;> fin_cases j <;> simp [H] at hij ⊢
  rw [M, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
    norm_smul, h, mul_one, Real.norm_eq_abs, sq_abs]

theorem minor_M (r : ℝ) (i : Fin 4) : CutNoise.minor (M r) i = 1 - 3 * r ^ 2 := by
  fin_cases i <;>
    simp +decide [CutNoise.minor, Matrix.det_fin_three, M, H, Fin.succAbove,
      Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem o_M (r : ℝ) : CutPauli.o (M r) = 4 * r ^ 3 := by
  simp +decide [CutPauli.o, M, H, Complex.real_smul,
    Complex.mul_re, Complex.mul_im]
  ring

theorem o_M_sq (r : ℝ) : (CutPauli.o (M r)) ^ 2 = 16 * r ^ 6 := by
  rw [o_M]
  ring

end CutSic
