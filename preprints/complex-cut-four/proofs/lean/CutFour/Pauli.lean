import CutFour.Pauli.Gram
import CutFour.Pauli.Atoms
import CutFour.Pauli.Average

/-!
# A two-phase criterion for rank-two Hermitian Gram matrices

With positive constant diagonal and rank two, the signed triple-product
orientation vanishes exactly for sums of two weighted phase projectors.
The forward direction realizes the isotropic residual plane in PAIRS 4.2.
-/

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
namespace CutPauli

/-- For rank two the two weights obtained from a zero orientation are
strictly positive. No separate positivity hypothesis on d is required. -/
theorem positive_two_phase {G : Matrix (Fin 4) (Fin 4) ℂ} {d : ℝ}
    (hp : G.PosSemidef) (hr : G.rank = 2) (hdiag : ∀ i, G i i = (d : ℂ))
    (ho : o G = 0) :
    ∃ (a b : ℝ) (x y : Fin 4 → ℂ), 0 < a ∧ 0 < b ∧ a + b = d ∧
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖y i‖ = 1) ∧
      G = a • Matrix.vecMulVec x (star x) + b • Matrix.vecMulVec y (star y) := by
  obtain ⟨u, v, hg⟩ := two_coordinates hp hr
  obtain ⟨a, b, x, y, ha, hb, hs, hx, hy, he⟩ := two_phase_of_coordinates hg hdiag ho
  refine ⟨a, b, x, y, ha.lt_of_ne ?_, hb.lt_of_ne ?_, hs, hx, hy, he⟩
  · intro h
    rw [he, ← h, zero_smul, zero_add, ← Matrix.smul_vecMulVec] at hr
    have hle := Matrix.rank_vecMulVec_le (b • y) (star y)
    rw [hr] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hle
  · intro h
    rw [he, ← h, zero_smul, add_zero, ← Matrix.smul_vecMulVec] at hr
    have hle := Matrix.rank_vecMulVec_le (a • x) (star x)
    rw [hr] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hle

/-- Rank-two orientation zero implication in Gram coordinates.
The explicit positive diagonal hypothesis is retained to match the target. -/
theorem two_phase_of_orientation_zero {G : Matrix (Fin 4) (Fin 4) ℂ} {d : ℝ}
    (hp : G.PosSemidef) (hr : G.rank = 2) (hdiag : ∀ i, G i i = (d : ℂ))
    (_hd : 0 < d) (ho : o G = 0) :
    ∃ (a b : ℝ) (x y : Fin 4 → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = d ∧
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, ‖y i‖ = 1) ∧
      G = a • Matrix.vecMulVec x (star x) + b • Matrix.vecMulVec y (star y) := by
  obtain ⟨a, b, x, y, ha, hb, hs, hx, hy, he⟩ := positive_two_phase hp hr hdiag ho
  exact ⟨a, b, x, y, ha.le, hb.le, hs, hx, hy, he⟩

/-- A phase projector in Gram coordinates. -/
private theorem phase_coordinates (x : Fin 4 → ℂ) (a : ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (ha : 0 ≤ a) :
    ∃ u : Fin 4 → ℂ, (∀ i, Complex.normSq (u i) = a) ∧
      ∀ i j, (a • Matrix.vecMulVec x (star x)) i j = conj (u i) * u j := by
  refine ⟨fun i => ↑(Real.sqrt a) * conj (x i), ?_, ?_⟩
  · intro i
    rw [map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt ha, Complex.normSq_eq_norm_sq,
      Complex.norm_conj, hx, one_pow, mul_one]
  · intro i j
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have h : (↑(Real.sqrt a) : ℂ) ^ 2 = a := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha]
    linear_combination -(x i * conj (x j)) * h

/-- Converse, also valid for a zero weight or dependent phase atoms. -/
theorem orientation_zero_of_two_phase {G : Matrix (Fin 4) (Fin 4) ℂ}
    {x y : Fin 4 → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (he : G = a • Matrix.vecMulVec x (star x) + b • Matrix.vecMulVec y (star y)) :
    o G = 0 := by
  obtain ⟨u, hu, hxu⟩ := phase_coordinates x a hx ha
  obtain ⟨v, hv, hyv⟩ := phase_coordinates y b hy hb
  have hg (i j) : G i j = conj (u i) * u j + conj (v i) * v j := by
    rw [he, Matrix.add_apply, hxu, hyv]
  have hz (i : Fin 3) : differences (fun j => bloch (u j) (v j)) i 2 = 0 := by
    simp only [differences, Matrix.of_apply, bloch_two, hu, hv, sub_self]
  have h := det_bloch hg
  rw [Matrix.det_fin_three] at h
  simp only [hz, mul_zero, zero_mul, add_zero, sub_zero] at h
  linarith only [h]

end CutPauli
