import CutFour.Noise.Model

/-! # Principal three-row determinants after a common diagonal shift -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutNoise

private theorem shifted_three {H : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 1) (hz : H.det = 0) :
    (H + (lam - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det.re =
      (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖H 0 1‖ ^ 2) +
        (1 - ‖H 0 2‖ ^ 2) + (1 - ‖H 1 2‖ ^ 2)) := by
  have hn (i j) : (↑‖H i j‖ : ℂ) ^ 2 = H i j * H j i := by
    have hs : conj (H i j) = H j i := hH.apply j i
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, hs]
  have he :
      (H + (lam - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det =
        H.det + Complex.ofReal ((lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖H 0 1‖ ^ 2) +
          (1 - ‖H 0 2‖ ^ 2) + (1 - ‖H 1 2‖ ^ 2))) := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp +decide [Matrix.add_apply, Matrix.smul_apply, hd, Complex.real_smul, hn]
    ring
  rw [he, hz, zero_add, Complex.ofReal_re]

/-- Deleting one label selects the three remaining edges in increasing order. -/
theorem minor_shift {C : Matrix (Fin 4) (Fin 4) ℂ}
    (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2) (i : Fin 4) :
    minor (shift C) i =
      (lam - 1) * (lam ^ 2 + lam - 2 + (1 - ‖C (i.succAbove 0) (i.succAbove 1)‖ ^ 2) +
        (1 - ‖C (i.succAbove 0) (i.succAbove 2)‖ ^ 2) +
        (1 - ‖C (i.succAbove 1) (i.succAbove 2)‖ ^ 2)) := by
  have hz : (C.submatrix i.succAbove i.succAbove).det = 0 := by
    by_contra h
    have hle := (C.rank_submatrix_le i.succAbove i.succAbove).trans hr
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hle
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hle
  simp only [minor, shift, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.submatrix_one _ Fin.succAbove_right_injective]
  exact shifted_three (hp.submatrix i.succAbove).1 (fun j => hd (i.succAbove j)) hz

end CutNoise
