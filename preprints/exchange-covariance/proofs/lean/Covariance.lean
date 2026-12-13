import Probability

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


lemma root_amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*Real.sqrt (a*b) ≤ a+b := by
  nlinarith only [Real.sq_sqrt (mul_nonneg ha hb),add_nonneg ha hb,sq_nonneg (a-b)]

lemma cov_apply {s p q i a b Z : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) (hi : 0 ≤ i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < Z) (hZ : Z = s+p+q+i)
    (h : |Real.sqrt (p*q)-Real.sqrt (i*s)| ≤ Real.sqrt (a*b)) :
    |i/Z-((i+p)/Z)*((i+q)/Z)| ≤ Real.sqrt ((a/Z)*(b/Z))/2 ∧
    Real.sqrt ((a/Z)*(b/Z))/2 ≤ ((a+b)/Z)/4 := by
  let x := Real.sqrt (p*q)
  let t := Real.sqrt (i*s)
  have hx : x^2 = p*q := Real.sq_sqrt (mul_nonneg hp hq)
  have ht : t^2 = i*s := Real.sq_sqrt (mul_nonneg hi hs)
  have hn : 0 ≤ x+t := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh : x+t ≤ Z/2 := by
    unfold x t
    linarith only [root_amgm hp hq,root_amgm hi hs,hZ]
  have h1 : i/Z-((i+p)/Z)*((i+q)/Z) = -((x-t)*(x+t))/Z^2 := by
    field_simp
    rw [hZ]
    linarith only [hx,ht]
  rw [root_scale ha hb hz.le,h1,abs_div,abs_neg,abs_mul,abs_of_nonneg hn,abs_of_pos
    (show 0 < Z^2 by positivity)]
  constructor
  · apply le_trans (div_le_div_of_nonneg_right (mul_le_mul h hh hn
      (Real.sqrt_nonneg _)) (sq_nonneg Z))
    exact le_of_eq (by field_simp)
  · field_simp
    linarith only [root_amgm ha hb]

variable {α : Type*} [DecidableEq α] [Fintype α] (M : Matroid α) (e f : α)

def cov (w : α → ℝ) := prob M w (fun B => e ∈ B ∧ f ∈ B) -
  prob M w (fun B => e ∈ B) * prob M w (fun B => f ∈ B)

/-- Two sharp probability bounds for the absolute covariance. -/
theorem exchange_cov (ne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hZ : 0 < total M w) :
    |cov M e f w| ≤ Real.sqrt (prob M w (move M e f) * prob M w (move M f e))/2 ∧
    Real.sqrt (prob M w (move M e f) * prob M w (move M f e))/2 ≤
      prob M w (fun B => move M e f B ∨ move M f e B)/4 := by
  unfold cov prob
  rw [joint_mass,marg_mass M w e f,other_marg M w e f,move_mass,move_mass,any_move]
  exact cov_apply (mass_nonneg M e f hw _ _) (mass_nonneg M e f hw _ _)
    (mass_nonneg M e f hw _ _) (mass_nonneg M e f hw _ _)
    (swaps_nonneg M e f hw) (swaps_nonneg M f e hw) hZ (total_split M w e f)
    (root_exchange M e f ne w hw)

/-- An absolute covariance bound for every positively weighted finite matroid. -/
theorem exchange_quarter (ne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    |cov M e f w| ≤ prob M w (fun B => move M e f B ∨ move M f e B)/4 := by
  obtain ⟨h1,h2⟩ := exchange_cov M e f ne w (fun i => (hw i).le) (total_pos M w hw)
  exact h1.trans h2

end Corr

