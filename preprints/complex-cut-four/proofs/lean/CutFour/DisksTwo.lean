import CutFour.DisksSchur

/-! # A two-row determinant test, including zero diagonal entries -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

def two (a b : ℝ) (z : ℂ) : Sq 2 := !![(a : ℂ),z;conj z,(b : ℂ)]

theorem two_hermitian (a b : ℝ) (z : ℂ) : (two a b z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [two]

theorem two_det (a b : ℝ) (z : ℂ) : (two a b z).det = ((a * b - ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  change (a : ℂ) * b - z * conj z = _
  rw [Complex.mul_conj',Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]

theorem two_iff (a b : ℝ) (z : ℂ) :
    (two a b z).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ ‖z‖ ^ 2 ≤ a * b := by
  constructor
  · intro hp
    have hd := hp.det_nonneg
    rw [two_det] at hd
    exact ⟨(Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1,
      (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 1))).1,
      sub_nonneg.mp (Complex.nonneg_iff.mp hd).1⟩
  · rintro ⟨ha,hb,hz⟩
    rcases hb.eq_or_lt with h | h
    · subst b
      rw [mul_zero] at hz
      have he : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
      subst z
      have he' : two a 0 0 = Matrix.diagonal (![(a : ℂ),0] : Fin 2 → ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [two]
      rw [he']
      apply Matrix.PosSemidef.diagonal
      intro i
      fin_cases i
      · exact Complex.nonneg_iff.mpr ⟨ha,rfl⟩
      · exact le_rfl
    have hp := (pivot (n := 1) (two_hermitian a b z) h rfl).1
    rw [hp]
    have he : schur (n := 1) (two a b z) b =
        Matrix.diagonal (fun _ : Fin 1 ↦ ((a - ‖z‖ ^ 2 / b : ℝ) : ℂ)) := by
      ext i j
      fin_cases i; fin_cases j
      change (a : ℂ) - z * conj z / (b : ℂ) = ((a - ‖z‖ ^ 2 / b : ℝ) : ℂ)
      rw [Complex.mul_conj',Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun _ ↦
      Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr hz),rfl⟩)

theorem two_pd_iff (a b : ℝ) (z : ℂ) :
    (two a b z).PosDef ↔ 0 < a ∧ 0 < b ∧ ‖z‖ ^ 2 < a * b := by
  constructor
  · intro hp
    have hd := hp.det_pos
    rw [two_det] at hd
    exact ⟨(Complex.pos_iff.mp (hp.diag_pos (i := 0))).1,
      (Complex.pos_iff.mp (hp.diag_pos (i := 1))).1,
      sub_pos.mp (Complex.pos_iff.mp hd).1⟩
  · rintro ⟨ha,hb,hz⟩
    have hp := (two_iff a b z).mpr ⟨ha.le,hb.le,hz.le⟩
    apply hp.posDef_iff_det_ne_zero.mpr
    rw [two_det,Complex.ofReal_ne_zero]
    exact (sub_pos.mpr hz).ne'

theorem pair_submatrix {n : ℕ} {C : Sq n} (hh : C.IsHermitian) (hc : ∀ i, C i i = 1)
    (i j : Fin n) : C.submatrix ![i,j] ![i,j] = two 1 1 (C i j) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [two,hc,← Complex.star_def,hh.apply]

end
end CutDisks
