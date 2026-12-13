import CutFour.Pauli.Orientation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# An explicit change of basis

A nonzero normal n gives an orthogonal complex pair of equal length.
In their coordinates the difference of squared moduli is proportional to
the inner product of the Bloch vector with n. The sum is already fixed by
the constant diagonal. Both squared moduli are therefore fixed.
-/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutPauli

/-- A nonzero solution of the scalar equation for the change of basis.
Trying both roots also covers either polar direction of the normal. -/
private theorem nonzero_root (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    ∃ h : ℝ, h ≠ 0 ∧ h ^ 2 - (n 0 ^ 2 + n 1 ^ 2) = 2 * h * n 2 := by
  let t := Real.sqrt (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)
  have ht : t ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hne : t ≠ 0 := by
    intro h
    apply hn
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    funext j
    fin_cases j
    · change n 0 = 0
      nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
    · change n 1 = 0
      nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)]
    · change n 2 = 0
      nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  by_cases h : n 2 + t = 0
  · refine ⟨n 2 - t, fun h' => hne (by linarith), ?_⟩
    linear_combination ht
  · refine ⟨n 2 + t, h, ?_⟩
    linear_combination ht

private def off (n : Fin 3 → ℝ) : ℂ := ⟨n 0, -n 1⟩

private def top (n : Fin 3 → ℝ) (h : ℝ) (u v : ℂ) : ℂ :=
  h * u + off n * v

private def bottom (n : Fin 3 → ℝ) (h : ℝ) (u v : ℂ) : ℂ :=
  -(conj (off n)) * u + h * v

private def scale (n : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  h ^ 2 + Complex.normSq (off n)

/-- Preservation of the whole Gram matrix up to one positive scalar. -/
private theorem rotate_pair (n : Fin 3 → ℝ) (h : ℝ) (u v w z : ℂ) :
    conj (top n h u v) * top n h w z + conj (bottom n h u v) * bottom n h w z =
      (scale n h : ℂ) * (conj u * w + conj v * z) := by
  rw [scale, Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj]
  simp only [top, bottom, map_mul, map_add, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

/-- The normal's linear functional gives the difference of intensities. -/
private theorem rotate_difference (n : Fin 3 → ℝ) (h : ℝ)
    (hh : h ^ 2 - (n 0 ^ 2 + n 1 ^ 2) = 2 * h * n 2) (u v : ℂ) :
    Complex.normSq (top n h u v) - Complex.normSq (bottom n h u v) =
      2 * h * (bloch u v ⬝ᵥ n) := by
  simp only [top, bottom, off, dotProduct, Fin.sum_univ_three, bloch_zero, bloch_one,
    bloch_two, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (u.re ^ 2 + u.im ^ 2 - (v.re ^ 2 + v.im ^ 2)) * hh

/-- Turn a plane in Bloch coordinates into two columns of constant modulus.
The factor s is strictly positive, so normalization can be postponed. -/
theorem constant_columns {G : Matrix (Fin 4) (Fin 4) ℂ} {u v : Fin 4 → ℂ} {d : ℝ}
    (hg : ∀ i j, G i j = conj (u i) * u j + conj (v i) * v j)
    (hd : ∀ i, G i i = (d : ℂ)) (ho : o G = 0) :
    ∃ (s : ℝ) (f g : Fin 4 → ℂ), 0 < s ∧
      (∀ i j, conj (f i) * f j + conj (g i) * g j = (s : ℂ) * G i j) ∧
      (∀ i, Complex.normSq (f i) = Complex.normSq (f 3)) ∧
      (∀ i, Complex.normSq (g i) = Complex.normSq (g 3)) ∧
      Complex.normSq (f 3) + Complex.normSq (g 3) = s * d := by
  obtain ⟨n, hn, hplane⟩ := normal_of_zero hg ho
  obtain ⟨h, hne, hh⟩ := nonzero_root n hn
  let f := fun i => top n h (u i) (v i)
  let g := fun i => bottom n h (u i) (v i)
  let s := scale n h
  have hs : 0 < s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (Complex.normSq_nonneg _)
  have hG (i j : Fin 4) : conj (f i) * f j + conj (g i) * g j = (s : ℂ) * G i j := by
    rw [hg]
    exact rotate_pair n h _ _ _ _
  have sum (i) : Complex.normSq (f i) + Complex.normSq (g i) = s * d := by
    have h' := hG i i
    rw [hd, mul_comm (conj (f i)), mul_comm (conj (g i)), Complex.mul_conj,
      Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_mul] at h'
    exact Complex.ofReal_injective h'
  have diff (i) : Complex.normSq (f i) - Complex.normSq (g i) =
      Complex.normSq (f 3) - Complex.normSq (g 3) := by
    dsimp only [f, g]
    rw [rotate_difference n h hh, rotate_difference n h hh, hplane]
  refine ⟨s, f, g, hs, hG, ?_, ?_, sum 3⟩
  · intro i
    linarith only [sum i, sum 3, diff i]
  · intro i
    linarith only [sum i, sum 3, diff i]

end CutPauli
