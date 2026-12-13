import CutFour.DisksTriple

/-! # The four scalar bounds are the principal three-row determinants -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutDisks
open CutFour (Out)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

variable {C : Out}

def minor (C : Out) (i : Fin 4) : ℂ :=
  (C.submatrix i.succAbove i.succAbove).det

private theorem minor_perm (C : Out) (i : Fin 4) (e : Equiv.Perm (Fin 3))
    (f : Fin 3 → Fin 4) (he : ∀ j, i.succAbove (e j) = f j) :
    minor C i = (C.submatrix f f).det := by
  have hf : i.succAbove ∘ e = f := funext he
  rw [minor, ← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix,hf]

theorem minor_one (hh : C.IsHermitian) (hc : ∀ i, C i i = 1) :
    minor C 0 = (d₁ C : ℂ) := by
  have he : C 3 2 = conj (C 2 3) := (hh.apply 3 2).symm
  rw [minor_perm C 0 (Equiv.refl _) ![1,2,3] (by decide), principal_det hh hc,
    he,Complex.norm_conj]
  rfl

theorem minor_two (hh : C.IsHermitian) (hc : ∀ i, C i i = 1) :
    minor C 1 = (d₂ C : ℂ) := by
  rw [minor_perm C 1 (Equiv.swap 1 2) ![0,3,2] (by decide), principal_det hh hc,
    mul_comm (C 0 2) (C 2 3),mul_comm (1 - ‖C 0 2‖ ^ 2)]
  rfl

theorem minor_three (hh : C.IsHermitian) (hc : ∀ i, C i i = 1) :
    minor C 2 = (d₃ C : ℂ) := by
  rw [minor_perm C 2 (Equiv.swap 1 2) ![0,3,1] (by decide), principal_det hh hc,
    mul_comm (C 0 1) (C 1 3),mul_comm (1 - ‖C 0 1‖ ^ 2)]
  rfl

theorem minor_four (hh : C.IsHermitian) (hc : ∀ i, C i i = 1) :
    minor C 3 = (d₄ C : ℂ) := by
  have he : C 1 0 = conj (C 0 1) := (hh.apply 1 0).symm
  rw [minor_perm C 3 ((Equiv.swap 0 1).trans (Equiv.swap 0 2)) ![1,2,0] (by decide),
    principal_det hh hc,he,Complex.norm_conj]
  rfl

theorem minors_nonneg (hp : C.PosSemidef) (hc : ∀ i, C i i = 1) :
    0 ≤ d₁ C ∧ 0 ≤ d₂ C ∧ 0 ≤ d₃ C ∧ 0 ≤ d₄ C := by
  have hm (i : Fin 4) : 0 ≤ minor C i := (hp.submatrix i.succAbove).det_nonneg
  have hs {r : ℝ} {i : Fin 4} (he : minor C i = (r : ℂ)) : 0 ≤ r :=
    (Complex.nonneg_iff.mp ((hm i).trans_eq he)).1
  exact ⟨hs (minor_one hp.isHermitian hc),hs (minor_two hp.isHermitian hc),
    hs (minor_three hp.isHermitian hc),hs (minor_four hp.isHermitian hc)⟩

theorem minors_pos (hp : C.PosDef) (hc : ∀ i, C i i = 1) :
    0 < d₁ C ∧ 0 < d₂ C ∧ 0 < d₃ C ∧ 0 < d₄ C := by
  have hm (i : Fin 4) : 0 < minor C i :=
    (hp.submatrix (e := i.succAbove) Fin.succAbove_right_injective).det_pos
  have hs {r : ℝ} {i : Fin 4} (he : minor C i = (r : ℂ)) : 0 < r :=
    (Complex.pos_iff.mp ((hm i).trans_eq he)).1
  exact ⟨hs (minor_one hp.isHermitian hc),hs (minor_two hp.isHermitian hc),
    hs (minor_three hp.isHermitian hc),hs (minor_four hp.isHermitian hc)⟩

theorem diagonal_nonneg (hp : C.PosSemidef) (hc : ∀ i, C i i = 1) :
    0 ≤ A C ∧ 0 ≤ E C ∧ 0 ≤ B C ∧ 0 ≤ D₀ C := by
  have hm (i j : Fin 4) : 0 ≤ 1 - ‖C i j‖ ^ 2 := by
    have h := hp.submatrix ![i,j]
    rw [pair_submatrix hp.isHermitian hc, two_iff] at h
    simpa using sub_nonneg.mpr h.2.2
  exact ⟨hm 1 3,hm 0 2,hm 2 3,hm 0 1⟩

theorem diagonal_pos (hp : C.PosDef) (hc : ∀ i, C i i = 1) :
    0 < A C ∧ 0 < E C ∧ 0 < B C ∧ 0 < D₀ C := by
  have hm (i j : Fin 4) (hi : Function.Injective ![i,j]) : 0 < 1 - ‖C i j‖ ^ 2 := by
    have h := hp.submatrix hi
    rw [pair_submatrix hp.isHermitian hc, two_pd_iff] at h
    simpa using sub_pos.mpr h.2.2
  exact ⟨hm 1 3 (by unfold Function.Injective; decide),
    hm 0 2 (by unfold Function.Injective; decide),
    hm 2 3 (by unfold Function.Injective; decide),
    hm 0 1 (by unfold Function.Injective; decide)⟩

end
end CutDisks
