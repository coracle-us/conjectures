import CutFour.Sic.Support

/-!
# The unique correlation attaining the tetrahedral support value

Equality in the PSD compression argument confines the columns to one
eigenspace. A hollow Hermitian matrix supported there has to vanish.
-/

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic

private abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

private theorem column_relations (u v z : ℂ) (s : ℝ)
    (h1 : -I * u + I * v + z = 0) (h2 : u + v = s * z) :
    2 * u = ((s:ℂ) - I) * z ∧ 2 * v = ((s:ℂ) + I) * z := by
  have h : v - u = I * z := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← mul_assoc, Complex.I_mul_I]
    linear_combination h1
  constructor
  · linear_combination h2 - h
  · linear_combination h2 + h

private theorem compare_columns {x y a b : ℂ} {s : ℝ}
    (h1 : 2 * x = ((s:ℂ) - I) * a) (h2 : 2 * y = ((s:ℂ) + I) * b)
    (hc : conj x = y) : conj a = b := by
  have hn : (s:ℂ) + I ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
  apply mul_left_cancel₀ hn
  have h := congrArg (conj : ℂ → ℂ) h1
  simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    sub_neg_eq_add, hc] at h
  exact h.symm.trans h2

private theorem hollow_zero {B : Four} (hb : B.IsHermitian) (hd : ∀ i, B i i = 0)
    (hs : H * B = Real.sqrt 3 • B) : B = 0 := by
  have h (i j : Fin 4) : (H * B) i j = ↑(Real.sqrt 3) * B i j := by
    rw [hs, Matrix.smul_apply, Complex.real_smul]
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 2
  have h30 := h 3 0
  have h31 := h 3 1
  have h32 := h 3 2
  have h33 := h 3 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four] at h0 h1 h2 h30 h31 h32 h33
  simp [H, hd] at h0 h1 h2 h30 h31 h32 h33
  obtain ⟨h10, h20⟩ := column_relations (B 1 0) (B 2 0) (B 3 0) (Real.sqrt 3)
    (by linear_combination h0) h30
  obtain ⟨h21, h01⟩ := column_relations (B 2 1) (B 0 1) (B 3 1) (Real.sqrt 3)
    (by linear_combination h1) (by linear_combination h31)
  obtain ⟨h02, h12⟩ := column_relations (B 0 2) (B 1 2) (B 3 2) (Real.sqrt 3)
    (by linear_combination h2) h32
  have f := compare_columns h10 h01 (hb.apply 0 1)
  have g := compare_columns h21 h12 (hb.apply 1 2)
  have k := compare_columns h02 h20 (hb.apply 2 0)
  have he : B 3 0 = B 3 2 := by rw [← g, ← f, starRingEnd_self_apply]
  have he' : B 3 1 = B 3 0 := by rw [← f, he, k, he]
  have hc (i j) : conj (B i j) = B j i := hb.apply j i
  have hrow := congrArg (conj : ℂ → ℂ) h33
  simp only [map_add, map_zero, hc] at hrow
  rw [he', ← he] at hrow
  have hz0 : B 3 0 = 0 := by linear_combination hrow / 3
  have hz1 := he'.trans hz0
  have hz2 := he.symm.trans hz0
  simp only [hz0, hz1, hz2, mul_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    at h10 h20 h21 h01 h02 h12
  have h03 : B 0 3 = 0 := by rw [← hc, hz0, map_zero]
  have h13 : B 1 3 = 0 := by rw [← hc, hz1, map_zero]
  have h23 : B 2 3 = 0 := by rw [← hc, hz2, map_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hd, h10, h20, h21, h01, h02, h12, h03, h13, h23, hz0, hz1, hz2]

private theorem supported {X : Four} (hp : X.PosSemidef) (hd : ∀ i, X i i = 1)
    (he : score X = 4 * Real.sqrt 3) : M (-rad) * X = 0 := by
  have ht : (M (-rad) * X * (M (-rad))ᴴ).trace = 0 := by
    apply Complex.ext
    · rw [score_gap hd, he, Complex.zero_re]
      linarith only [rad_mul_sqrt]
    · exact (Complex.nonneg_iff.mp
        (hp.mul_mul_conjTranspose_same (M (-rad))).trace_nonneg).2.symm
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.star_eq_conjTranspose] at hD
  have h0 : M (-rad) * Dᴴ = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (M (-rad)) Dᴴ D, ← hD]
    exact ht
  rw [hD, ← Matrix.mul_assoc, h0, Matrix.zero_mul]

/-- The rank-two correlation is the unique elliptope maximizer. -/
theorem correlation_equality {X : Matrix (Fin 4) (Fin 4) ℂ} (hp : X.PosSemidef)
    (hd : ∀ i, X i i = 1) : score X = 4 * Real.sqrt 3 ↔ X = M rad := by
  have hm : score (M rad) = 4 * Real.sqrt 3 := by
    rw [score_M]
    apply mul_left_cancel₀ rad_pos.ne'
    linarith only [rad_mul_sqrt, rad_sq]
  constructor
  · intro h
    let B := X - M rad
    have hb : B.IsHermitian := hp.1.sub (M_hermitian rad)
    have hd' (i) : B i i = 0 := by simp [B, hd, M_diag]
    have hzero : M (-rad) * B = 0 := by
      rw [show B = X - M rad from rfl, Matrix.mul_sub, supported hp hd h,
        supported M_psd (M_diag rad) hm, sub_self]
    have hB : B = rad • (H * B) := by
      rw [M, neg_smul, Matrix.add_mul, Matrix.one_mul, Matrix.neg_mul,
        Matrix.smul_mul, ← sub_eq_add_neg] at hzero
      exact sub_eq_zero.mp hzero
    have hs : H * B = Real.sqrt 3 • B := by
      calc
        _ = (Real.sqrt 3 * rad) • (H * B) := by rw [mul_comm, rad_mul_sqrt, one_smul]
        _ = _ := by rw [mul_smul, ← hB]
    exact sub_eq_zero.mp (hollow_zero hb hd' hs)
  · intro h
    rw [h, hm]

end CutSic
