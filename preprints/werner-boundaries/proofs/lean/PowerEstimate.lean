import PowerSites

/-! # Exact homogeneous powers for a pure term -/
noncomputable section
open Finset
namespace WBBoundary
variable {α E Y : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {r a : ℕ} {C h b : ℝ} {x : α → E} {y : α → Y}
  {U S T : Finset α} {i j : α}

namespace Outputs
variable (o : Outputs U x y h) (c : Circuits α r C)
include o c

theorem large_outside (hs : S ⊆ U) (hsc : S.card+1 = r) (hi : i ∈ U) (his : i ∉ S)
    (ht : T ⊆ U) (hd : Disjoint T (insert i S))
    (hb : 0 ≤ b) (hbi : b ≤ ‖y i‖) (hbt : ∀ k ∈ T, b ≤ ‖y k‖)
    (hj : j ∉ U) (hj0 : 0 < ‖y j‖) (hje : Real.sqrt (defect c y) ≤ ‖y j‖) :
    b ^ (T.card + 1) ≤ h * (C+1) ^ (T.card+1) * Real.sqrt (defect c y) ^ T.card := by
  let e := Real.sqrt (defect c y)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hjs : j ∉ S := fun g => hj (hs g)
  have hjt : j ∉ T := fun g => hj (ht g)
  have hij := ne_of_mem_of_not_mem hi hj
  obtain ⟨d,hd',hdle⟩ := o.cut_extra c hi hs his hsc hjs hij.symm
  have ha : d*b ≤ (C+1)*‖y j‖ := by
    refine (mul_le_mul_of_nonneg_left hbi hd'.nonneg).trans (hdle.trans ?_)
    linarith only [hje]
  have hc : (insert i S).card = r := by rw [card_insert_of_notMem his, hsc]
  have hbound : ‖y j‖ * b ^ T.card ≤ h * e ^ T.card * d := by
    apply o.pivot_bound hi hij hs his ht hd hjs hjt hb he hd'
    intro k hk
    obtain ⟨u,hu,hu'⟩ := o.cut c (ht hk) (insert_subset_iff.mpr ⟨hi,hs⟩)
      (disjoint_left.mp hd hk) hc
    exact ⟨u,hu,(mul_le_mul_of_nonneg_left (hbt k hk) hu.nonneg).trans hu'⟩
  have hc' : 1 ≤ C+1 := by linarith [c.size]
  apply le_of_mul_le_mul_left _ hj0
  calc
    ‖y j‖ * b ^ (T.card+1) = (‖y j‖ * b ^ T.card) * b := by rw [pow_succ, mul_assoc]
    _ ≤ h * e ^ T.card * d * b := mul_le_mul_of_nonneg_right hbound hb
    _ = h * e ^ T.card * (d*b) := by ring
    _ ≤ h * e ^ T.card * ((C+1)*‖y j‖) := mul_le_mul_of_nonneg_left ha
      (mul_nonneg o.nonneg (pow_nonneg he _))
    _ = ‖y j‖ * (h * (C+1)^1 * e ^ T.card) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hj0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc' (by omega)) o.nonneg) (pow_nonneg he _)

theorem small_outside (hs : S ⊆ U) (hsc : S.card+1 = r) (_hi : i ∈ U) (his : i ∉ S)
    (ht : T ⊆ U) (hd : Disjoint T (insert i S))
    (hb : 0 ≤ b) (hbi : b ≤ ‖y i‖) (hbt : ∀ k ∈ T, b ≤ ‖y k‖)
    (hj : j ∉ U) (hje : ‖y j‖ ≤ Real.sqrt (defect c y)) :
    b ^ (T.card+1) ≤ h * (C+1) ^ (T.card+1) * Real.sqrt (defect c y) ^ T.card := by
  let e := Real.sqrt (defect c y)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hc' : 1 ≤ C+1 := by linarith [c.size]
  have hc : 0 ≤ C := zero_le_one.trans c.size
  have hbound : ‖y i‖ * b ^ T.card ≤ h * ((C+1)*e) ^ T.card := by
    rw [disjoint_insert_right] at hd
    apply o.many_bound hs ht hd.2 his hd.1 hb (by positivity)
    intro k hk
    obtain ⟨d,hdr,hdle⟩ := o.cut_extra c (ht hk) hs (disjoint_left.mp hd.2 hk) hsc
      (fun g => hj (hs g)) (ne_of_mem_of_not_mem (ht hk) hj).symm
    refine ⟨d,hdr,(mul_le_mul_of_nonneg_left (hbt k hk) hdr.nonneg).trans (hdle.trans ?_)⟩
    change e + C*‖y j‖ ≤ _
    rw [add_mul, one_mul, add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hje hc) _
  rw [mul_pow, ← mul_assoc] at hbound
  rw [pow_succ', show Real.sqrt (defect c y) = e from rfl]
  exact (mul_le_mul_of_nonneg_right hbi (pow_nonneg hb _)).trans (hbound.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc' (by omega)) o.nonneg)
      (pow_nonneg he _)))

theorem power (hu : U.card = r+a) (hn : r+a < Fintype.card α) :
    signal y ^ (a+1) ≤ D (Fintype.card α) r a C (h^2) * defect c y ^ a := by
  obtain ⟨b,hb,hbh,heq,hcases⟩ := o.pivot_scale c (by omega)
  let e := Real.sqrt (defect c y)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hh := o.nonneg
  have hh' : 1 ≤ C + 1 := by linarith [c.size]
  have hr := c.rho_pos (by omega)
  have step : b^(a+1) ≤ h * (C+1)^(a+1) * e^a := by
    rcases hcases with hlarge|hp
    · rw [pow_succ']
      exact mul_le_mul (hbh.trans (le_mul_of_one_le_right hh (one_le_pow₀ hh')))
        (pow_le_pow_left₀ hb hlarge _) (pow_nonneg hb _) (by positivity)
    obtain ⟨S,T,i,hs,hsc,hi,his,ht,htc,hd,hbi,hbt⟩ := split_sites hu c.order hp
    by_cases hj : ∃ j, j ∉ U ∧ 0 < ‖y j‖ ∧ e ≤ ‖y j‖
    · obtain ⟨j,hj,hj0,hje⟩ := hj
      rw [← htc]
      exact o.large_outside c hs hsc hi his ht hd hb hbi hbt hj hj0 hje
    obtain ⟨j,_,hj'⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ)
      (by rw [card_univ, hu]; exact hn)
    have hje : ‖y j‖ ≤ e := le_of_not_gt (fun hgt =>
      hj ⟨j,hj',he.trans_lt hgt,hgt.le⟩)
    rw [← htc]
    exact o.small_outside c hs hsc hi his ht hd hb hbi hbt hj' hje
  let p := rho (Fintype.card α) r C
  have ht : (Real.sqrt (signal y))^(a+1) ≤ h * ((C+1) * p) ^ (a+1) * e^a := by
    rw [← heq, mul_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_right step (pow_nonneg hr.le (a+1))).trans
      (le_of_eq (by unfold p; ring))
  have ht' := pow_le_pow_left₀ (pow_nonneg (Real.sqrt_nonneg _) _) ht 2
  rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, Real.sq_sqrt (signal_nonneg _), mul_pow,
    mul_pow, ← pow_mul, Nat.mul_comm _ 2, ← pow_mul, Nat.mul_comm a 2, pow_mul e,
    show e ^ 2 = defect c y from Real.sq_sqrt (defect_nonneg _ _)] at ht'
  unfold D bZero
  rwa [one_div, div_inv_eq_mul]

end Outputs
end WBBoundary
