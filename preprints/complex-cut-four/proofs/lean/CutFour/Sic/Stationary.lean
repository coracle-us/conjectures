import CutFour.Sic.Face

/-! # Constraints on any hollow Hermitian support of the contact point -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic.Normal

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ
abbrev Phase := Fin 4 → ℂ

variable {G : Four}

/-- The four atoms of the barycentre are all maximizers. -/
theorem all_equal
    (hm : ∀ x : Phase, (∀ i, ‖x i‖ = 1) → (G * atom x).trace.re ≤ (G * M (1/2)).trace.re)
    (a : Fin 4) : (G * atom (vertex a)).trace.re = (G * M (1/2)).trace.re := by
  have h (k : Fin 4) := hm (vertex k) (vertex_norm k)
  have e : (G * M (1/2)).trace.re =
      (1/4) * ((G * atom (vertex 0)).trace.re + (G * atom (vertex 1)).trace.re +
        (G * atom (vertex 2)).trace.re + (G * atom (vertex 3)).trace.re) := by
    simp only [vertex_average, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
      Matrix.trace_add, Complex.smul_re, Complex.add_re, smul_eq_mul]
  fin_cases a <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;>
    linarith only [e, h 0, h 1, h 2, h 3]

private theorem real_of_maximum (c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (c * conj z).re ≤ c.re) : c.im = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hunit : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  have he : c * conj (c / (‖c‖ : ℂ)) = (‖c‖ : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn)]
  have hh := h _ hunit
  rw [he, Complex.ofReal_re] at hh
  exact Complex.abs_re_eq_norm.mp ((Complex.abs_re_le_norm _).antisymm (hh.trans (le_abs_self _)))

/-- Vary one coordinate of the phase vector. The pure quadratic term
vanishes because the direction is hollow. -/
private theorem single_change (hg : G.IsHermitian) (hd : ∀ i, G i i = 0)
    (x : Phase) (i : Fin 4) (b : ℂ) :
    (G * atom (x + Pi.single i b)).trace.re =
      (G * atom x).trace.re + 2 * ((G *ᵥ x) i * conj b).re := by
  let d : Phase := Pi.single i b
  have h1 : (G * Matrix.vecMulVec x (star d)).trace = (G *ᵥ x) i * conj b := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, show d = Pi.single i b from rfl,
      Pi.star_single, dotProduct_single, Complex.star_def]
  have h2 : (G * Matrix.vecMulVec d (star x)).trace = conj ((G *ᵥ x) i * conj b) := by
    rw [← h1, ← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_vecMulVec, star_star, hg.eq, Matrix.trace_mul_comm]
  have h3 : (G * Matrix.vecMulVec d (star d)).trace = 0 := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, show d = Pi.single i b from rfl,
      Pi.star_single, dotProduct_single]
    change (G i ⬝ᵥ Pi.single i b) * star b = 0
    rw [dotProduct_single, hd, zero_mul, zero_mul]
  change (G * atom (x+d)).trace.re = _
  simp only [atom, star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.mul_add,
    Matrix.trace_add, h1, h2, h3, add_zero, Complex.add_re, Complex.conj_re]
  ring

/-- Single-coordinate optimality at any maximizing phase vector. -/
theorem stationary (hg : G.IsHermitian) (hd : ∀ i, G i i = 0)
    (x : Phase) (hx : ∀ i, ‖x i‖ = 1)
    (hm : ∀ y : Phase, (∀ i, ‖y i‖ = 1) → (G * atom y).trace.re ≤ (G * atom x).trace.re)
    (i : Fin 4) : ((G *ᵥ x) i * conj (x i)).im = 0 := by
  apply real_of_maximum
  intro z hz
  let b := (z - 1) * x i
  have hy (j : Fin 4) : ‖(x + (Pi.single i b : Phase)) j‖ = 1 := by
    by_cases hj : j = i
    · subst j
      rw [Pi.add_apply, Pi.single_eq_same, show x i + b = z * x i by unfold b; ring,
        norm_mul, hz, hx, one_mul]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, hx]
  have h := hm (x + Pi.single i b) hy
  have he : (G *ᵥ x) i * conj b =
      (G *ᵥ x) i * conj (x i) * conj z - (G *ᵥ x) i * conj (x i) := by
    simp only [b, map_mul, map_sub, map_one]
    ring
  rw [single_change hg hd, he, Complex.sub_re] at h
  linarith only [h]

end CutSic.Normal
