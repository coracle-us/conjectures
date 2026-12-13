import Reserve

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr.Pair


theorem reserve_scalar {x y k l s i u v p : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hl : 0 < l) (hk : 0 < k)
    (hi : l*p = i) (ht : l*v = x+y) (hlow : (l*v)^2 ≤ i*(k*x))
    (hup : (l*s-u)^2 ≤ s*y) :
    (l*s-u)^2 ≤ s*l*v*(1-v/(k*p)) := by
  have hq : 0 < k*p := mul_pos hk hp
  rw [← hi] at hlow
  have he : l*v*(v/(k*p)) ≤ x := by
    rw [← mul_div_assoc,div_le_iff₀ hq]
    apply le_of_mul_le_mul_left _ hl
    linarith only [hlow]
  apply le_trans hup
  calc
    s*y ≤ s*(l*v-l*v*(v/(k*p))) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht,he]) hs.le
    _ = _ := by ring

theorem odds_scalar {s l i u v p c : ℝ} (hp : 0 < p) (hs : 0 < s) (hl : 0 < l)
    (hv : 0 ≤ v) (hi : l*p = i) (hc : 0 ≤ c) (hle : c ≤ 1) (hc' : 0 < v → 0 < c)
    (he : (l*s-u)^2 ≤ s*l*v*(1-c)) :
    (3+c)*i*s ≤ 4*p*(u+v) ∧ 3*i*s < 4*p*(u+v) ∧
    (l*s-u)^2 ≤ s*l*v ∧ (0 < v → (l*s-u)^2 < s*l*v) := by
  have h1 : (l*s-u)^2 ≤ s*l*v := by
    linarith only [he,mul_nonneg (mul_nonneg (mul_nonneg hs.le hl.le) hv) hc]
  have h2 : 0 < v → (l*s-u)^2 < s*l*v := by
    intro hv'
    linarith only [he,mul_pos (mul_pos (mul_pos hs hl) hv') (hc' hv')]
  have h3 : (3+c)*l*s ≤ 4*(u+v) := by
    by_cases h : c < 1
    · apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hs hl) (sub_pos.mpr h))
      linarith only [sq_nonneg (2*(l*s-u)-s*l*(1-c)),he]
    have hv0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hs.le hl.le) hv) (sub_nonpos.mpr (le_of_not_gt h))
    have hu : l*s-u = 0 := sq_eq_zero_iff.mp (le_antisymm (he.trans hv0) (sq_nonneg _))
    rw [le_antisymm hle (le_of_not_gt h)]; linarith
  rw [← hi]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left h3 hp.le],?_,h1,h2⟩
  rcases hv.eq_or_lt with h|h
  · rw [← h] at h1 ⊢
    have hu : l*s-u = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using h1) (sq_nonneg _))
    linarith only [mul_pos (mul_pos hl hp) hs,congrArg (fun z => p*z) hu]
  linarith only [mul_le_mul_of_nonneg_left h3 hp.le,
    mul_pos (mul_pos (mul_pos (hc' h) hl) hp) hs]

end Corr.Pair
