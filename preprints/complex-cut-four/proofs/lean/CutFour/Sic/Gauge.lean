import CutFour.Sic.General

/-! # Removing the phases of the last column -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic

variable {C : Matrix (Fin 4) (Fin 4) ℂ}

private def gauge (C : Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (star z) * C * Matrix.diagonal z

private theorem gauge_entry (z : Fin 4 → ℂ) (i j) :
    gauge C z i j = conj (z i) * C i j * z j := by
  rw [gauge, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, Complex.star_def]

private theorem gauge_rank (hr : C.rank ≤ 2) (z : Fin 4 → ℂ) :
    (gauge C z).rank ≤ 2 :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)

private theorem gauge_hermitian (hC : C.IsHermitian) (z : Fin 4 → ℂ) :
    (gauge C z).IsHermitian := by
  apply Matrix.ext
  intro i j
  have h : conj (C j i) = C i j := hC.apply i j
  rw [Matrix.conjTranspose_apply, gauge_entry, gauge_entry, Complex.star_def, map_mul,
    map_mul, starRingEnd_self_apply, h]
  ring

/-- With three diagonal phases we can put all three entries above the
last diagonal position at the same positive real number. -/
theorem fix_last_column (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) :
    ∃ (z : Fin 4 → ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ), (∀ i, ‖z i‖ = 1) ∧
      B.IsHermitian ∧ (∀ i, B i i = 1) ∧ B.rank ≤ 2 ∧
      (∀ i j, i ≠ j → ‖B i j‖ ^ 2 = 1/3) ∧ (∀ i, i ≠ 3 → B i 3 = ↑rad) ∧
      ∀ i j, C i j = z i * B i j * conj (z j) := by
  let z := fun i => if i = 3 then (1 : ℂ) else C i 3 / ↑rad
  have h3 : z 3 = 1 := by simp [z]
  have hz (i) : ‖z i‖ = 1 := by
    by_cases hi : i = 3
    · rw [hi, h3, norm_one]
    · have h : ‖C i 3‖ = rad := by
        apply (sq_eq_sq₀ (norm_nonneg _) rad_pos.le).mp
        rw [he i 3 hi, rad_sq]
      dsimp only [z]
      rw [if_neg hi, norm_div, h, Complex.norm_real, Real.norm_of_nonneg rad_pos.le,
        div_self rad_pos.ne']
  have hunit (i) : z i * conj (z i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  refine ⟨z, gauge C z, hz, gauge_hermitian hp.1 z, ?_, gauge_rank hr z, ?_, ?_, ?_⟩
  · intro i
    rw [gauge_entry, hd, mul_one, mul_comm, hunit]
  · intro i j hij
    rw [gauge_entry, norm_mul, norm_mul, Complex.norm_conj, hz, hz, one_mul, mul_one, he i j hij]
  · intro i hi
    have h : C i 3 = z i * ↑rad := by
      dsimp only [z]
      rw [if_neg hi, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr rad_pos.ne')]
    rw [gauge_entry, h3, mul_one, h, ← mul_assoc, mul_comm (conj (z i)), hunit, one_mul]
  · intro i j
    rw [gauge_entry]
    calc
      _ = z i * conj (z i) * C i j * (z j * conj (z j)) := by rw [hunit, hunit, one_mul, mul_one]
      _ = _ := by ring

end CutSic
