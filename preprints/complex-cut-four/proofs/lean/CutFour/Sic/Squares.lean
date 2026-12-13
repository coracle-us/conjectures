import CutFour.Sic.Line
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # A three-square support certificate for the tetrahedral matrix -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic

def atom (x : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec x (star x)

def score (X : Matrix (Fin 4) (Fin 4) ℂ) : ℝ := (H * X).trace.re

/-- Three unit phases modulo simultaneous negation parametrize four
phases modulo multiplication by a common phase. -/
def lift (u v w : ℂ) : Fin 4 → ℂ := ![u*v*w, u, v, w]

private theorem unit_prod {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]

private theorem scalar_atom (x : Fin 4 → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    atom (z • x) = atom x := by
  apply Matrix.ext
  intro i j
  change z * x i * conj (z * x j) = x i * conj (x j)
  rw [map_mul]
  calc
    _ = z * conj z * (x i * conj (x j)) := by ring
    _ = _ := by rw [unit_prod hz, one_mul]

private theorem lift_negative (u v w : ℂ) :
    atom (lift (-u) (-v) (-w)) = atom (lift u v w) := by
  have he : lift (-u) (-v) (-w) = (-1 : ℂ) • lift u v w := by
    funext i
    fin_cases i <;> simp [lift]
  rw [he, scalar_atom _ _ (by simp)]

/-- Choose the sign of the common square root to make the first real
linear form nonnegative. This removes a duplication at the contact points. -/
theorem lift_exists (x : Fin 4 → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      0 ≤ u.re - u.im ∧ atom x = atom (lift u v w) := by
  let p := x 1 * x 2 * x 3
  have hp : ‖p‖ = 1 := by simp [p, hx]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x 0 * conj p) (by decide : 0 < (2:ℕ))
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, hz, norm_mul, hx, Complex.norm_conj, hp, one_mul, one_pow]
  have he : lift (z * x 1) (z * x 2) (z * x 3) = z • x := by
    funext i
    fin_cases i
    · change z * x 1 * (z * x 2) * (z * x 3) = z * x 0
      calc
        _ = z * (z ^ 2 * p) := by unfold p; ring
        _ = _ := by rw [hz, mul_assoc (x 0), mul_comm (conj p), unit_prod hp, mul_one]
    all_goals rfl
  have hn' (i) : ‖z * x i‖ = 1 := by rw [norm_mul, hn, hx, one_mul]
  have he' : atom x = atom (lift (z * x 1) (z * x 2) (z * x 3)) := by
    rw [he, scalar_atom _ _ hn]
  rcases le_total 0 ((z * x 1).re - (z * x 1).im) with h | h
  · exact ⟨_, _, _, hn' 1, hn' 2, hn' 3, h, he'⟩
  · refine ⟨-(z * x 1), -(z * x 2), -(z * x 3), ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_neg, hn']
    · rw [norm_neg, hn']
    · rw [norm_neg, hn']
    · rw [Complex.neg_re, Complex.neg_im]
      linarith only [h]
    · rw [lift_negative, ← he']

private theorem score_atom (x : Fin 4 → ℂ) :
    score (atom x) = 2 * (-(x 0 * conj (x 1)).im + (x 0 * conj (x 2)).im +
      (x 0 * conj (x 3)).re - (x 1 * conj (x 2)).im + (x 1 * conj (x 3)).re +
      (x 2 * conj (x 3)).re) := by
  simp only [score, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp [H, atom, Matrix.vecMulVec_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The exact phase support slack is the sum of three real squares. -/
theorem support_sos (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    6 - score (atom (lift u v w)) =
      (u.re - u.im - (v.re + v.im)) ^ 2 +
      (u.re + u.im - (w.re + w.im)) ^ 2 +
      (v.re - v.im - (w.re - w.im)) ^ 2 := by
  have h1 : u * v * w * conj u = v * w := by
    calc
      _ = u * conj u * (v * w) := by ring
      _ = _ := by rw [unit_prod hu, one_mul]
  have h2 : u * v * w * conj v = u * w := by
    calc
      _ = v * conj v * (u * w) := by ring
      _ = _ := by rw [unit_prod hv, one_mul]
  have h3 : u * v * w * conj w = u * v := by
    rw [mul_assoc, unit_prod hw, mul_one]
  have hn (a : ℂ) (h : ‖a‖ = 1) : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  rw [score_atom]
  simp only [show lift u v w 0 = u * v * w from rfl, show lift u v w 1 = u from rfl,
    show lift u v w 2 = v from rfl, show lift u v w 3 = w from rfl]
  rw [h1, h2, h3]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination -2 * hn u hu - 2 * hn v hv - 2 * hn w hw

theorem phase_bound (x : Fin 4 → ℂ) (hx : ∀ i, ‖x i‖ = 1) : score (atom x) ≤ 6 := by
  obtain ⟨u, v, w, hu, hv, hw, _, he⟩ := lift_exists x hx
  rw [he]
  apply sub_nonneg.mp
  rw [support_sos u v w hu hv hw]
  positivity

end CutSic
