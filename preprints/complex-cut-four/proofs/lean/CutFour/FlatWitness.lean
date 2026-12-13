import CutFour.FlatTranslate

/-! # The rank-four lower bound is attained at every degree

Evaluate the four phase vectors on each monomial and take their equal-weight Gram
matrix. No extra rank condition is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutFlat
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section

variable {m : ℕ}

def evaluate (k : Fin 4) (p : Q m) : ℂ := ∏ i, atom k i.castSucc ^ p.val i

private theorem evaluate_unit (k : Fin 4) (p : Q m) : ‖evaluate k p‖ = 1 := by
  simp [evaluate, norm_prod, atom_unit]

private theorem evaluate_axis (k : Fin 4) (p : Q m) (i : Fin 3) (h : p.val = axis i) :
    evaluate k p = atom k i.castSucc := by
  simp [evaluate, h, axis, apply_ite]

private theorem evaluate_first (hm : 2 ≤ m) (k i : Fin 4) :
    evaluate k (first hm i) = atom k i := by
  fin_cases i
  · exact evaluate_axis k _ 0 rfl
  · exact evaluate_axis k _ 1 rfl
  · exact evaluate_axis k _ 2 rfl
  · change evaluate k (first hm 3) = atom k 3
    have hzero : (first hm 3).val = 0 := rfl
    have hone : atom k 3 = 1 := rfl
    simp [evaluate, hzero, hone]

private theorem evaluate_difference (k : Fin 4) (p q r s : Q m)
    (h : ∀ i, (p.val i : ℤ) - q.val i = (r.val i : ℤ) - s.val i) :
    evaluate k p * conj (evaluate k q) = evaluate k r * conj (evaluate k s) := by
  have hm : evaluate k p * evaluate k s = evaluate k r * evaluate k q := by
    unfold evaluate
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := h i
    rw [← pow_add, ← pow_add, show p.val i + s.val i = r.val i + q.val i by omega]
  have hc (t : Q m) : evaluate k t * conj (evaluate k t) = 1 := by
    rw [Complex.mul_conj', evaluate_unit]
    simp
  calc
    _ = (evaluate k p * conj (evaluate k q)) * (evaluate k s * conj (evaluate k s)) := by
      rw [hc, mul_one]
    _ = (evaluate k p * evaluate k s) * (conj (evaluate k q) * conj (evaluate k s)) := by ring
    _ = (evaluate k r * conj (evaluate k s)) * (evaluate k q * conj (evaluate k q)) := by
      rw [hm]
      ring
    _ = _ := by rw [hc, mul_one]

private def W (m : ℕ) : Matrix (Q m) (Fin 4) ℂ :=
  Matrix.of fun p k ↦ evaluate k p / 2

def moments (m : ℕ) : Matrix (Q m) (Q m) ℂ := W m * (W m)ᴴ

private theorem moments_entry (p q : Q m) :
    moments m p q = ∑ k, (1/4 : ℝ) • (evaluate k p * star (evaluate k q)) := by
  rw [moments, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  norm_num [W, Matrix.conjTranspose_apply, Complex.real_smul, Complex.star_def,
    Complex.conj_ofNat]
  ring

theorem moments_psd (m : ℕ) : (moments m).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem moments_difference (m : ℕ) : Difference (moments m) := by
  intro p q r s h
  rw [moments_entry, moments_entry]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : ℂ ↦ (1/4 : ℝ) • z) (evaluate_difference k p q r s h)

theorem moments_first (hm : 2 ≤ m) : (moments m).submatrix (first hm) (first hm) = X := by
  rw [← average]
  ext i j
  simp only [Matrix.submatrix_apply, moments_entry, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, evaluate_first]

theorem moments_rank (hm : 2 ≤ m) : (moments m).rank = 4 := by
  apply le_antisymm _ (extension_rank_ge hm (moments_psd m) (moments_difference m)
    (moments_first hm))
  exact (Matrix.rank_mul_le_left _ _).trans ((W m).rank_le_card_width.trans_eq
    (Fintype.card_fin _))

end
end CutFlat
