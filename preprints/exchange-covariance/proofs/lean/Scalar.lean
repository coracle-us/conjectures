import Imports
/-!
A scalar inequality and a weighted sum of squares.
All clique transfers in this development are allowed to be signed.
-/
open Finset
noncomputable section
namespace Corr

lemma poly {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ 16*x^2*(1-x+(8*Real.sqrt 2-11)*x^2)-4*x-1 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have h1 : 0 ≤ 8*Real.sqrt 2-11 := by nlinarith
  have h2 : 0 ≤ x^2 - ((4+Real.sqrt 2)/7)*x - (1+2*Real.sqrt 2)/28 := by
    have h3 : Real.sqrt 2 ≤ 3/2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hx)]
  have hid : 16*x^2*(1-x+(8*Real.sqrt 2-11)*x^2)-4*x-1 =
       16*(8*Real.sqrt 2-11)*(x-(1+Real.sqrt 2)/2)^2 *
         (x^2-((4+Real.sqrt 2)/7)*x-(1+2*Real.sqrt 2)/28) := by
    ring_nf
    norm_num [show Real.sqrt 2 ^ 4 = 4 by
                calc
                  _ = (Real.sqrt 2 ^ 2)^2 := by ring
                  _ = 4 := by rw [hr]; norm_num,
              show Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 by
                rw [pow_succ, hr], hr]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) h2

lemma conclude {b p t x : ℝ} (hb : 0 < b) (hx : 1 ≤ x) (ht : t = b*x)
    (h : 16*x^2*(b*x^2) - b - 4*t ≤ 16*x^2*(p-b+t)) :
    4*t^2 ≤ (3+2*Real.sqrt 2)*b*p := by
  have h0 : 0 < 16*x^2 := by positivity
  have h1 : (12 - 8*Real.sqrt 2)*(b*x^2) ≤ p := by
    apply (mul_le_mul_iff_right₀ h0).mp
    rw [ht] at h
    linarith only [h, mul_nonneg hb.le (poly hx)]
  have hp : 0 ≤ (3+2*Real.sqrt 2)*b := by positivity
  rw [ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hp)
  apply le_of_eq
  linear_combination 16*b^2*x^2 * (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma lineSq (J : Finset ι) (f : ι → ℝ) (a c : ℝ) :
    2*a*c*(∑ j ∈ J, f j) - J.card*c^2 ≤ a^2*(∑ j ∈ J, (f j)^2) := by
  simp only [mul_sum]
  have h : ∑ j ∈ J, (2*a*c*f j - c^2) ≤ ∑ j ∈ J, a^2*f j^2 := by
    apply sum_le_sum
    intro j _
    nlinarith only [sq_nonneg (a*f j-c)]
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using h

/-- Evaluate a square with opposite constant terms on the two parts of the basis list. -/
lemma shifted (Q L : Finset ι) (hL : L ⊆ Q) (W : ι → ℝ)
    (x : ℝ) (ht : ∑ j ∈ Q, W j = Q.card*x) :
    16*x^2*((Q.card:ℝ)*x^2) + 16*x^2*L.card - 16*x*(∑ j ∈ L, W j) - Q.card ≤
       16*x^2*(∑ j ∈ Q, (W j)^2) := by
  have hA := lineSq L W (4*x) (4*x^2-1)
  have hB := lineSq (Q \ L) W (4*x) (4*x^2+1)
  rw [sum_sdiff_eq_sub hL, ht, sum_sdiff_eq_sub hL, card_sdiff_of_subset hL,
    Nat.cast_sub (card_le_card hL)] at hB
  linarith only [hA,hB]

end Corr
