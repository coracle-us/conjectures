import CutFour.Noise.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A three-dimensional determinant bound with a rigidity term

For a positive semidefinite matrix of trace T at most one, retain half the
sum of squared differences of the diagonal entries as a nonnegative slack.
All inequalities remain polynomial at a zero eigenvalue or zero trace.
-/

noncomputable section
namespace CutNoise
open Matrix

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

private theorem trace_square (h : G.IsHermitian) :
    (G * G).trace = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      trace_diagonal]
  simp [sq]

/-- The sum of the three terms a(b-c)^2 for the eigenvalues a,b,c is
nonnegative, including at singular matrices. -/
private theorem spectral_bounds (hp : G.PosSemidef) :
    (G * G).trace ≤ G.trace ^ 2 ∧
    18 * G.det ≤ G.trace * (G.trace ^ 2 - (G * G).trace) := by
  let a := hp.1.eigenvalues 0
  let b := hp.1.eigenvalues 1
  let c := hp.1.eigenvalues 2
  have ha : 0 ≤ a := hp.eigenvalues_nonneg 0
  have hb : 0 ≤ b := hp.eigenvalues_nonneg 1
  have hc : 0 ≤ c := hp.eigenvalues_nonneg 2
  rw [trace_square hp.1, hp.1.trace_eq_sum_eigenvalues, hp.1.det_eq_prod_eigenvalues,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.prod_univ_three]
  change a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 ∧
    18 * (a * b * c) ≤ (a + b + c) * ((a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2))
  constructor
  · linarith only [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
  · linarith only [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
      mul_nonneg hc (sq_nonneg (a - b))]

private def spread (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (G 0 0 - G 1 1) ^ 2 + (G 1 1 - G 2 2) ^ 2 + (G 2 2 - G 0 0) ^ 2

private theorem symm_entry (h : G.IsHermitian) (i j) : G j i = G i j := by
  simpa only [star_trivial] using h.apply i j

private theorem spread_identity (h : G.IsHermitian) :
    3 * (G * G).trace = G.trace ^ 2 + spread G +
      6 * ((G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 1 2) ^ 2) := by
  simp only [trace, diag_apply, Fin.sum_univ_three, mul_apply, spread]
  rw [symm_entry h 0 1, symm_entry h 0 2, symm_entry h 1 2]
  ring

private theorem retained_slack (hp : G.PosSemidef) (htr : G.trace ≤ 1) :
    27 * G.det + spread G / 2 ≤
      G.trace ^ 2 - 3 * ((G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 1 2) ^ 2) := by
  obtain ⟨hs, hd⟩ := spectral_bounds hp
  have h := mul_le_mul_of_nonneg_right htr (sub_nonneg.mpr hs)
  linarith only [hd, h, spread_identity hp.1]

theorem determinant_bound (hp : G.PosSemidef) (htr : G.trace ≤ 1) :
    27 * G.det ≤ G.trace ^ 2 - 3 * ((G 0 1) ^ 2 + (G 0 2) ^ 2 + (G 1 2) ^ 2) := by
  have hs : 0 ≤ spread G := by unfold spread; positivity
  linarith only [retained_slack hp htr, hs]

/-- Equality at the unit-trace maximum pins down all nine entries. -/
theorem determinant_rigid (hp : G.PosSemidef) (htr : G.trace = 1) (hd : 27 * G.det = 1) :
    G = (1/3 : ℝ) • 1 := by
  have hs := retained_slack hp htr.le
  rw [htr, hd, spread] at hs
  have hz : G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 1 2 = 0 ∧ G 0 0 = G 1 1 ∧ G 1 1 = G 2 2 := by
    have h := sq_nonneg (G 2 2 - G 0 0)
    have h1 := sq_nonneg (G 0 0 - G 1 1)
    have h2 := sq_nonneg (G 1 1 - G 2 2)
    have h3 := sq_nonneg (G 0 1)
    have h4 := sq_nonneg (G 0 2)
    have h5 := sq_nonneg (G 1 2)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hs, h, h1, h2, h3, h4, h5]
  obtain ⟨hx, hy, hz', hab, hbc⟩ := hz
  simp only [trace, diag_apply, Fin.sum_univ_three] at htr
  have ha : G 0 0 = 1/3 := by linarith only [htr, hab, hbc]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, one_apply, symm_entry hp.1 0 1, symm_entry hp.1 0 2,
      symm_entry hp.1 1 2, hx, hy, hz', ← hbc, ← hab, ha]

end CutNoise
