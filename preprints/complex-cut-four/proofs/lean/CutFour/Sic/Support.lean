import CutFour.Sic.Vertices
import Mathlib.Analysis.Convex.Hull

/-! # Exact support values in the hollow Hermitian direction H -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic

def phaseAtoms : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
  {X | ∃ x : Fin 4 → ℂ, (∀ i, ‖x i‖ = 1) ∧ X = atom x}

def elliptope : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem H_hollow (i : Fin 4) : H i i = 0 := by fin_cases i <;> simp [H]

theorem H_ne_zero : H ≠ 0 := by
  intro h
  have he : H 0 3 = 0 := by rw [h]; rfl
  exact one_ne_zero (show (1:ℂ) = 0 from he)

theorem score_combo (a b : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    score (a • A + b • B) = a * score A + b * score B := by
  simp only [score, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem phase_max : IsGreatest (score '' phaseAtoms) 6 := by
  refine ⟨⟨atom (vertex 0), ⟨vertex 0, vertex_norm 0, rfl⟩, vertex_score 0⟩, ?_⟩
  rintro _ ⟨X, ⟨x, hx, rfl⟩, rfl⟩
  exact phase_bound x hx

theorem cut_max : IsGreatest (score '' convexHull ℝ phaseAtoms) 6 := by
  have hh : convexHull ℝ phaseAtoms ⊆ {X | score X ≤ 6} := by
    apply convexHull_min
    · rintro X ⟨x, hx, rfl⟩
      exact phase_bound x hx
    · intro A ha B hb a b ha' hb' hab
      change score A ≤ 6 at ha
      change score B ≤ 6 at hb
      change score (a • A + b • B) ≤ 6
      rw [score_combo]
      linarith only [mul_le_mul_of_nonneg_left ha ha', mul_le_mul_of_nonneg_left hb hb', hab]
  constructor
  · exact Set.image_mono (subset_convexHull ℝ phaseAtoms) phase_max.1
  · rintro _ ⟨X, hX, rfl⟩
    exact hh hX

theorem rad_mul_sqrt : rad * Real.sqrt 3 = 1 := by
  rw [rad, div_mul_cancel₀ _ (by positivity : Real.sqrt 3 ≠ 0)]

theorem neg_tight : M (-rad) * M (-rad) = M (-rad) + M (-rad) := by
  have hsq : (rad • H) * (rad • H) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← sq, H_square, smul_smul, smul_smul,
      ← sq, rad_sq]
    norm_num
  rw [M, neg_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, hsq]
  abel

theorem score_gap {X : Matrix (Fin 4) (Fin 4) ℂ} (hd : ∀ i, X i i = 1) :
    (M (-rad) * X * (M (-rad))ᴴ).trace.re = 2 * (4 - rad * score X) := by
  have htr : X.trace = 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, hd]
    norm_num
  rw [(M_hermitian (-rad)).eq, Matrix.trace_mul_cycle, neg_tight, Matrix.add_mul,
    Matrix.trace_add, M, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, htr, Complex.add_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
  unfold score
  norm_num
  ring

theorem correlation_bound {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hp : X.PosSemidef) (hd : ∀ i, X i i = 1) : score X ≤ 4 * Real.sqrt 3 := by
  have h := (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same (M (-rad))).trace_nonneg).1
  rw [score_gap hd] at h
  apply le_of_mul_le_mul_left _ rad_pos
  linarith only [h, rad_mul_sqrt]

theorem score_M (r : ℝ) : score (M r) = 12 * r := by
  have htr : H.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, H_hollow]
  rw [score, M, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← sq, H_square,
    Matrix.trace_add, htr, zero_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  norm_num
  ring

theorem correlation_max : IsGreatest (score '' elliptope) (4 * Real.sqrt 3) := by
  refine ⟨⟨M rad, ⟨M_psd, M_diag rad⟩, ?_⟩, ?_⟩
  · rw [score_M]
    apply mul_left_cancel₀ rad_pos.ne'
    linarith only [rad_mul_sqrt, rad_sq]
  · rintro _ ⟨X, ⟨hp, hd⟩, rfl⟩
    exact correlation_bound hp hd

/-- H attains the sharp hollow support ratio in both conventions. -/
theorem hollow_ratio :
    H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
    IsGreatest (score '' convexHull ℝ phaseAtoms) 6 ∧
    IsGreatest (score '' elliptope) (4 * Real.sqrt 3) ∧
    sSup (score '' elliptope) / sSup (score '' convexHull ℝ phaseAtoms) = 2 / Real.sqrt 3 ∧
    sSup (score '' convexHull ℝ phaseAtoms) / sSup (score '' elliptope) = Real.sqrt 3 / 2 := by
  refine ⟨H_hermitian, H_hollow, H_ne_zero, cut_max, correlation_max, ?_, ?_⟩
  all_goals
    rw [cut_max.csSup_eq, correlation_max.csSup_eq]
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end CutSic
