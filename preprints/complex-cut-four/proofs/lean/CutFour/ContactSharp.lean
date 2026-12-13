import CutFour.ShortModel

/-! # Sharpness of the rank hypothesis in the five-coordinate contact theorem

The admissible five-row matrix below has rank two. Its paired block is already a
convex combination of two unit phase projectors. The extra coordinate on either
of the paired rays in its range has modulus zero or two.
-/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutContact.Sharp

noncomputable section

abbrev J := Option (I 2)

def a (p : J) : ℂ := p.elim 2 (phase 1 ![1,1])
def b (p : J) : ℂ := p.elim 0 (phase (-1) ![1,-1])

def D : Matrix J J ℂ := (1 / 4 : ℝ) • Matrix.vecMulVec a (star a) +
  (3 / 4 : ℝ) • Matrix.vecMulVec b (star b)

theorem psd : D.PosSemidef :=
  ((Matrix.posSemidef_vecMulVec_self_star a).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add
    ((Matrix.posSemidef_vecMulVec_self_star b).smul (by norm_num : (0 : ℝ) ≤ 3 / 4))

theorem diag (i : J) : D i i = 1 := by
  rcases i with _ | ⟨d,i⟩
  · norm_num [D, a, b, Matrix.vecMulVec_apply, Complex.real_smul]
  · cases d <;> fin_cases i <;>
      norm_num [D, a, b, phase, Matrix.vecMulVec_apply, Complex.real_smul]

theorem paired : Paired (D.submatrix some some) := by
  refine ⟨fun i ↦ diag (some i), ?_, ?_⟩ <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [D, a, b, phase, Matrix.vecMulVec_apply, Complex.real_smul]

theorem mixture : D.submatrix some some ∈ convexHull ℝ (atoms 2) := by
  have h₁ : Matrix.vecMulVec (a ∘ some) (star (a ∘ some)) ∈ atoms 2 :=
    ⟨1, ![1,1], norm_one, fun i ↦ by fin_cases i <;> simp, rfl⟩
  have h₂ : Matrix.vecMulVec (b ∘ some) (star (b ∘ some)) ∈ atoms 2 :=
    ⟨-1, ![1,-1], by simp, fun i ↦ by fin_cases i <;> simp, rfl⟩
  exact convex_convexHull ℝ (atoms 2) (subset_convexHull ℝ _ h₁) (subset_convexHull ℝ _ h₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)

theorem ranks : D.rank = 2 ∧ (D.submatrix some some).rank = 2 := by
  let F : Matrix J (Fin 2) ℂ := Matrix.of fun p ↦ ![(1 / 4 : ℝ) • a p,(3 / 4 : ℝ) • b p]
  let V : Matrix (Fin 2) J ℂ := Matrix.of ![star a, star b]
  have he : D = F * V := by
    ext i j : 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [D, F, V, Matrix.vecMulVec_apply, mul_assoc]
  have hu : D.rank ≤ 2 := by
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using F.rank_le_card_width)
  let g : Fin 2 → I 2 := fun i ↦ (false,i)
  have hdet : ((D.submatrix some some).submatrix g g).det ≠ 0 := by
    norm_num [Matrix.det_fin_two, g, D, a, b, phase, Matrix.vecMulVec_apply, Complex.real_smul]
  have hl := Matrix.rank_submatrix_le (D.submatrix some some) g g
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hl
  have hm := Matrix.rank_submatrix_le D some some
  exact ⟨le_antisymm hu (hl.trans hm), le_antisymm (hm.trans hu) hl⟩

private theorem relations (z : J → ℂ) (hz : z ∈ LinearMap.range D.mulVecLin) :
    z (some (false,0)) = z (some (true,1)) ∧
    z (some (false,1)) = z (some (true,0)) ∧
    z none = z (some (false,0)) + z (some (false,1)) := by
  obtain ⟨v,rfl⟩ := hz
  simp only [Matrix.mulVecLin_apply, D, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply, op_smul_eq_mul, Complex.real_smul]
  norm_num [a, b, phase]
  ring

theorem no_contact :
    ¬ ∃ (s η : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      (fun p : Option (I 2) ↦ p.elim η (phase s u)) ∈ LinearMap.range D.mulVecLin := by
  rintro ⟨s,η,u,_,hη,hu,hz⟩
  obtain ⟨h₁,h₂,h₃⟩ := relations _ hz
  simp only [Option.elim_some, Option.elim_none, phase, Bool.false_eq_true, if_false, if_true]
    at h₁ h₂ h₃
  have he : (u 0)^2 = (u 1)^2 := by
    calc
      (u 0)^2 = s * u 1 * u 0 := by rw [← h₁, pow_two]
      _ = s * u 0 * u 1 := by ring
      _ = (u 1)^2 := by rw [← h₂, pow_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rw [h₃, h, ← two_mul, norm_mul, hu] at hη
    norm_num at hη
  · rw [h₃, h, neg_add_cancel, norm_zero] at hη
    exact zero_ne_one hη

/-- Keeping all other hypotheses of contact but taking rank two does not suffice. -/
theorem rank_two_fails :
    ∃ M : Matrix (Option (I 2)) (Option (I 2)) ℂ, M.PosSemidef ∧ (∀ i, M i i = 1) ∧
      Paired (M.submatrix some some) ∧ M.rank = 2 ∧ (M.submatrix some some).rank = 2 ∧
      M.submatrix some some ∈ convexHull ℝ (atoms 2) ∧
      ¬ ∃ (s η : ℂ) (u : Fin 2 → ℂ), ‖s‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧
        (fun p : Option (I 2) ↦ p.elim η (phase s u)) ∈ LinearMap.range M.mulVecLin :=
  ⟨D, psd, diag, paired, ranks.1, ranks.2, mixture, no_contact⟩

end
end CutContact.Sharp
