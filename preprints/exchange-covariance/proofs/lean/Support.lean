import Correlation

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


variable {ι : Type*} [DecidableEq ι] {I S Q P : Finset ι} {C D : ι → Finset ι}
  {s t z : ℝ}

lemma contribution (L : Finset ι) (a : ι → ι → ℝ) (h : I.card*s^2=z)
    (b c : ℝ) :
    2*b*c*(∑ j ∈ L, s*loadAt I C a j) - z*c^2 ≤
      b^2*(∑ i ∈ I, (∑ j ∈ C i ∩ L, a i j)^2) := by
  have ha := lineSq I (fun i => ∑ j ∈ C i ∩ L, a i j) b (c*s)
  rw [← mul_sum, loadAt_subsum, ← h]
  linarith only [ha]

set_option maxHeartbeats 800000 in
lemma chart_support (T : Chart I S Q P C D) (F : Flows I S C D s t) (hst : s*t=1)
    (hC : ∀ i ∈ I, C i ⊆ Q) (hL : ∀ i ∈ I, Colored (C i) (Q \ P) S D)
    (hR : ∀ j ∈ S, Colored (D j) (Q \ P) I C)
    (hs : I.card*s^2=z) (ht : S.card*t^2=z) (hz : 0 < z) (hb : Q.Nonempty) :
    z^3 ≤ ((Q \ P).card:ℝ)*(P \ Q).card*z +
      (P ∩ Q).card*(z+(Q \ P).card)*(z+(P \ Q).card) := by
  let W j := s * loadAt I C F.a j
  let u : ℝ := (Q \ P).card
  let v : ℝ := (P \ Q).card
  let w : ℝ := (P ∩ Q).card
  let b := z*u+w*(z+u)
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hq : u + w = Q.card := by
    unfold u w
    rw [inter_comm P Q, ← Nat.cast_add, card_sdiff_add_card_inter]
  have hpos : 0 < b := by
    have ha : 0 < (Q.card:ℝ) := by exact_mod_cast hb.card_pos
    unfold b
    rw [← hq] at ha
    nlinarith only [mul_pos hz ha, mul_nonneg hw hu]
  have hW : ∑ j ∈ Q, W j = z := by
    unfold W
    rw [← mul_sum, loadAt_sum hC, sum_congr rfl F.massA, sum_const, nsmul_eq_mul]
    linarith only [hs]
  have h1 := contribution (C := C) (Q \ P) F.a hs b (z*u)
  have h2 := contribution (C := D) (Q \ P) F.b ht b (z*u)
  simp_rw [← F.balance] at h2
  have h3 := lineSq (Q \ P) W b (z^2)
  have h4 := lineSq (P ∩ Q) W b (z*(z+u))
  have h5 := energy T F hst hC hL hR
  rw [hs,ht] at h5
  have h6 : ∀ f : ι → ℝ, ∑ j ∈ P ∩ Q, f j = ∑ j ∈ Q, f j - ∑ j ∈ Q \ P, f j := by
    intro f
    rw [← sum_sdiff_eq_sub (show Q \ P ⊆ Q from sdiff_subset)]
    congr 1
    ext i
    simp
    tauto
  rw [h6,hW,h6] at h4
  have h7 : 2*b*z*(z+u)*z -
      (u*(z^2)^2+w*(z*(z+u))^2+z*(z*u)^2) ≤ b^2*(z+v) := by
    unfold W u v w at *
    linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left h5 (sq_nonneg b)]
  apply (mul_le_mul_iff_right₀ hpos).mp
  change b*z^3 ≤ b*(u*v*z+w*(z+u)*(z+v))
  unfold b at h7 ⊢
  linarith only [h7]


lemma support_ineq {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 < z)
    (h : z^3 ≤ u*v*z+w*(z+u)*(z+v)) :
    z ≤ Real.sqrt ((v+w)*(u+w)) + w := by
  let x := Real.sqrt ((v+w)*(u+w))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = (v+w)*(u+w) := Real.sq_sqrt (by positivity)
  by_contra! h'
  change x + w < z at h'
  have h1 : x^2 < (z-w)^2 := by nlinarith only [h',hx]
  have h2 : u*v ≤ z^2 := by
    nlinarith only [h1,hx2,mul_nonneg hu hw,mul_nonneg hv hw,
      mul_nonneg (show 0 ≤ z-w by linarith) hw]
  linarith only [h,mul_lt_mul_of_pos_left h1 hz, mul_le_mul_of_nonneg_left h2 hw,
    congrArg (z * ·) hx2]

namespace Pair
variable {α : Type*} [DecidableEq α] [Fintype α] (d : Pair α)

def W := d.P ∩ d.Q

lemma overlap_pos (hi : d.I.Nonempty) (hs : d.S.Nonempty) :
    Real.sqrt ((d.I.card:ℝ)*d.S.card) ≤ Real.sqrt ((d.P.card:ℝ)*d.Q.card) + d.W.card := by
  have hq := d.nonemptyQ hi hs
  obtain ⟨s,t,hst,h1,h2,⟨F⟩⟩ := transfers hi hs (Cne hs) (Dne hi) (compatible hi hs hq)
  have hz : 0 < Real.sqrt ((d.I.card:ℝ)*d.S.card) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hi.card_pos hs.card_pos)
  have h := chart_support (chart hq) F hst (fun i _ => filter_subset _ _) d.lower_colors
    d.upper_colors h1 h2 hz hq
  have hle := support_ineq (by positivity) (by positivity) (by positivity) hz h
  rw [← Nat.cast_add, card_sdiff_add_card_inter, inter_comm d.P d.Q, ← Nat.cast_add,
    card_sdiff_add_card_inter, inter_comm d.Q d.P] at hle
  exact hle
end Pair

end Corr
