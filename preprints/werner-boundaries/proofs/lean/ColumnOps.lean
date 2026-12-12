import ExteriorData

/-! # Column changes on alternating outputs -/
noncomputable section
open Finset
namespace WBBoundary
variable {α E Y : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {h d b p : ℝ} {x : α → E} {y : α → Y} {U S T : Finset α} {i j : α}

namespace Outputs
theorem skip_insert {u v : α} {L : Finset α} : u ∉ insert v L ↔ u ≠ v ∧ u ∉ L := by simp
variable (o : Outputs U x y h)
include o

theorem shift_sum (hi : i ∈ U) (hij : i ≠ j) (hs : S ⊆ U) (his : i ∉ S) (hjs : j ∉ S)
    (v : α → E) (a : α → ℂ) :
    o.F j (Function.update v i (v i + ∑ k ∈ S, a k • v k)) = o.F j v := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [skip_insert] at his hjs
    rw [insert_subset_iff] at hs
    rw [sum_insert hk, add_comm (a k • v k), ← add_assoc]
    let w := Function.update v i (v i + ∑ l ∈ S, a l • v l)
    have e := o.shift j i k hi hs.1 hij hjs.1.symm his.1 w (a k)
    simp only [w, Function.update_self, Function.update_of_ne his.1.symm,
      Function.update_idem] at e
    exact e.trans (ih hs.2 his.2 hjs.2)

theorem change (hi : i ∈ U) (hij : i ≠ j) (hs : S ⊆ U) (his : i ∉ S) (hjs : j ∉ S)
    (hd : Residual x i S d) (v : α → E) (hvi : v i = x i) (hvs : ∀ k ∈ S, v k = x k) :
    ∃ w : α → E, (∀ k, k ≠ i → w k = v k) ∧ o.F j w = o.F j v ∧
      (∏ k ∈ U, ‖w k‖) = (∏ k ∈ U, ‖v k‖) * d := by
  obtain ⟨a, rfl⟩ := hd
  let w := Function.update v i (v i + ∑ k ∈ S, a k • v k)
  have hwi : w i = x i + ∑ k ∈ S, a k • x k := by
    simp only [w, Function.update_self, hvi]
    exact congrArg (x i + ·) (sum_congr rfl (fun k hk => by rw [hvs k hk]))
  have hw : ∀ k, k ≠ i → w k = v k := fun _ hne => Function.update_of_ne hne _ _
  refine ⟨w, hw, o.shift_sum hi hij hs his hjs v a, ?_⟩
  have he : (∏ k ∈ U.erase i, ‖w k‖) = ∏ k ∈ U.erase i, ‖v k‖ :=
    prod_congr rfl (fun k hk => by rw [hw k (mem_erase.mp hk).1])
  rw [← prod_erase_mul U (fun k => ‖w k‖) hi, ← prod_erase_mul U (fun k => ‖v k‖) hi,
    he, hwi, hvi, o.unit i hi, mul_one]

theorem one_bound (hi : i ∈ U) (hij : i ≠ j) (hs : S ⊆ U) (his : i ∉ S) (hjs : j ∉ S)
    (hd : Residual x i S d) : ‖y j‖ ≤ h * d := by
  obtain ⟨w, _, hw, he⟩ := o.change hi hij hs his hjs hd x rfl (fun _ _ => rfl)
  have e := o.bound j w
  rwa [hw, o.eval, he, prod_eq_one o.unit, one_mul] at e

theorem many_changes (hs : S ⊆ U) (ht : T ⊆ U) (hdis : Disjoint T S)
    (hjs : j ∉ S) (hjt : j ∉ T) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hd : ∀ i ∈ T, ∃ d, Residual x i S d ∧ d * b ≤ p) :
    ∃ v : α → E, (∀ k, k ∉ T → v k = x k) ∧ o.F j v = y j ∧
      (∏ k ∈ U, ‖v k‖) * b ^ T.card ≤ p ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨x, fun _ _ => rfl, o.eval j, ?_⟩
    simp [prod_eq_one o.unit]
  | @insert i T hi ih =>
    rw [disjoint_insert_left] at hdis
    rw [insert_subset_iff] at ht
    rw [skip_insert] at hjt
    obtain ⟨v,hv,he,hbnd⟩ := ih ht.2 hdis.2 hjt.2 (fun k hk => hd k (mem_insert_of_mem hk))
    obtain ⟨d,hd',hdle⟩ := hd i (mem_insert_self _ _)
    obtain ⟨w,hw,hew,hwprod⟩ := o.change ht.1 hjt.1.symm hs hdis.1 hjs hd' v (hv i hi)
      (fun k hk => hv k (disjoint_right.mp hdis.2 hk))
    refine ⟨w, fun k hk => (hw k (skip_insert.mp hk).1).trans
      (hv k (skip_insert.mp hk).2), hew.trans he, ?_⟩
    rw [card_insert_of_notMem hi, pow_succ, pow_succ, hwprod, mul_mul_mul_comm]
    exact mul_le_mul hbnd hdle (mul_nonneg hd'.nonneg hb) (pow_nonneg hp _)

theorem many_bound (hs : S ⊆ U) (ht : T ⊆ U) (hdis : Disjoint T S)
    (hjs : j ∉ S) (hjt : j ∉ T) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hd : ∀ i ∈ T, ∃ d, Residual x i S d ∧ d * b ≤ p) :
    ‖y j‖ * b ^ T.card ≤ h * p ^ T.card := by
  obtain ⟨v, _, he, hbnd⟩ := o.many_changes hs ht hdis hjs hjt hb hp hd
  rw [← he]
  exact (mul_le_mul_of_nonneg_right (o.bound j v) (pow_nonneg hb _)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hbnd o.nonneg))

theorem pivot_bound (hi : i ∈ U) (hij : i ≠ j) (hs : S ⊆ U) (his : i ∉ S)
    (ht : T ⊆ U) (hdis : Disjoint T (insert i S)) (hjs : j ∉ S) (hjt : j ∉ T)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hd : Residual x i S d)
    (hother : ∀ k ∈ T, ∃ u, Residual x k (insert i S) u ∧ u * b ≤ p) :
    ‖y j‖ * b ^ T.card ≤ h * p ^ T.card * d := by
  obtain ⟨v,hv,he,hbnd⟩ := o.many_changes (insert_subset_iff.mpr ⟨hi,hs⟩) ht hdis
    (skip_insert.mpr ⟨hij.symm,hjs⟩) hjt hb hp hother
  obtain ⟨w, _, hew, hwprod⟩ := o.change hi hij hs his hjs hd v
    (hv i (disjoint_right.mp hdis (mem_insert_self _ _)))
    (fun k hk => hv k (disjoint_right.mp hdis (mem_insert_of_mem hk)))
  rw [← he, ← hew]
  refine (mul_le_mul_of_nonneg_right (o.bound j w) (pow_nonneg hb _)).trans ?_
  rw [hwprod, mul_assoc h, mul_right_comm _ d, ← mul_assoc h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd o.nonneg) hd.nonneg

end Outputs
end WBBoundary
