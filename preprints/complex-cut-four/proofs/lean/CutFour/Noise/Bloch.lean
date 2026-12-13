import CutFour.Noise.Model
import CutFour.Pauli.Gram
import Mathlib.Tactic.Linarith

/-! # Unit Bloch vectors for four-label correlations of rank at most two -/

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
open CutPauli
namespace CutNoise

variable {C : Matrix (Fin 4) (Fin 4) ℂ}

/-- Rank two uses Gram factorization. In lower rank all two-row minors
vanish, so the first row alone suffices and the second coordinate can be zero. -/
theorem coordinates (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2) :
    ∃ u v : Fin 4 → ℂ, ∀ i j, C i j = conj (u i) * u j + conj (v i) * v j := by
  rcases hr.eq_or_lt with h | h
  · exact two_coordinates hp h
  refine ⟨fun i => C 0 i, fun _ => 0, ?_⟩
  intro i j
  have hz : (C.submatrix ![0, i] ![0, j]).det = 0 := by
    by_contra h0
    have hle := C.rank_submatrix_le ![0, i] ![0, j]
    rw [Matrix.rank_of_det_ne_zero h0, Fintype.card_fin] at hle
    exact h.not_ge hle
  have hsym : conj (C 0 i) = C i 0 := hp.1.apply i 0
  rw [Matrix.det_fin_two] at hz
  change C 0 0 * C i j - C 0 j * C i 0 = 0 at hz
  rw [hd, one_mul, mul_comm (C 0 j)] at hz
  rw [hsym, mul_zero, add_zero]
  exact sub_eq_zero.mp hz

private theorem spinor_unit (u v : ℂ) (h : conj u * u + conj v * v = 1) :
    Complex.normSq u + Complex.normSq v = 1 := by
  rw [mul_comm (conj u), mul_comm (conj v), Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)

private theorem unit_bloch (u v : ℂ) (h : Complex.normSq u + Complex.normSq v = 1) :
    bloch u v ⬝ᵥ bloch u v = 1 := by
  calc
    _ = (Complex.normSq u + Complex.normSq v) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, bloch_zero, bloch_one, bloch_two,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    _ = 1 := by rw [h, one_pow]

private theorem bloch_dot (u v w z : ℂ) (h : Complex.normSq u + Complex.normSq v = 1)
    (h' : Complex.normSq w + Complex.normSq z = 1) :
    bloch u v ⬝ᵥ bloch w z = 2 * ‖conj u * w + conj v * z‖ ^ 2 - 1 := by
  calc
    _ = 2 * ‖conj u * w + conj v * z‖ ^ 2 -
        (Complex.normSq u + Complex.normSq v) * (Complex.normSq w + Complex.normSq z) := by
      simp only [dotProduct, Fin.sum_univ_three, bloch_zero, bloch_one, bloch_two,
        Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im]
      ring
    _ = _ := by rw [h, h', one_mul]

/-- The four Bloch vectors are unit vectors. Their squared distances
encode the six pair correlations, and their oriented volume encodes o. -/
theorem bloch_realization (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) (hr : C.rank ≤ 2) :
    ∃ p : Fin 4 → Fin 3 → ℝ, (∀ i, p i ⬝ᵥ p i = 1) ∧
      (∀ i j, (p i - p j) ⬝ᵥ (p i - p j) = 4 * (1 - ‖C i j‖ ^ 2)) ∧
      (differences p).det = 4 * o C := by
  obtain ⟨u, v, hg⟩ := coordinates hp hd hr
  have h (i) := spinor_unit _ _ ((hg i i).symm.trans (hd i))
  let p := fun i => bloch (u i) (v i)
  have hu (i) : p i ⬝ᵥ p i = 1 := unit_bloch _ _ (h i)
  refine ⟨p, hu, ?_, det_bloch hg⟩
  intro i j
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hu,
    dotProduct_comm (p j) (p i), hg]
  dsimp only [p]
  rw [bloch_dot _ _ _ _ (h i) (h j)]
  ring

end CutNoise
