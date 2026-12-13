import Swaps

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


open Filter Topology
variable {α : Type*} [DecidableEq α] [Fintype α] (M : Matroid α) (e f : α)

lemma swap_scale (w : α → ℝ) (x : ℝ) (A : Set α) (ha : M.IsBase A) :
    swapMass M e f (fun i => w i / x) = swapMass M e f w / x^A.ncard := by
  unfold swapMass
  rw [sum_div]
  apply sum_congr rfl
  intro B hb
  have he := ((mem_swappable _ _ _).mp hb).1.ncard_eq_ncard_of_isBase ha
  rw [Set.ncard_coe_finset] at he
  rw [prod_div_distrib,prod_const,he]

lemma mass_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : Bool) :
    0 ≤ mass M w e f u v := sum_nonneg (fun _ _ => prod_nonneg fun i _ => hw i)

lemma swaps_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ swapMass M e f w := sum_nonneg (fun _ _ => prod_nonneg fun i _ => hw i)

lemma root_scale {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt ((a/c)*(b/c)) = Real.sqrt (a*b)/c := by
  rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg ha hb),Real.sqrt_mul_self hc]

/-- Each directed exchange is counted on full bases, with its own marked weight. -/
theorem root_exchange (ne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |Real.sqrt (mass M w e f true false * mass M w e f false true) -
     Real.sqrt (mass M w e f true true * mass M w e f false false)| ≤
    Real.sqrt (swapMass M e f w * swapMass M f e w) := by
  let m (x : ℝ) (i : α) := ⌈w i*x⌉₊+1
  let a (x : ℝ) (i : α) := (m x i:ℝ)/x
  have lim (i : α) : Tendsto (fun x => a x i) atTop (𝓝 (w i)) := by
    have hz : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [a,m,add_div] using (tendsto_nat_ceil_mul_div_atTop (hw i)).add hz
  have mb (u v : Bool) : Tendsto (fun x => mass M (a x) e f u v) atTop
      (𝓝 (mass M w e f u v)) :=
    tendsto_finsetSum _ fun B _ => tendsto_finsetProd B (fun i _ => lim i)
  have sw (i j : α) : Tendsto (fun x => swapMass M i j (a x)) atTop
      (𝓝 (swapMass M i j w)) :=
    tendsto_finsetSum _ fun B _ => tendsto_finsetProd B (fun i _ => lim i)
  refine le_of_tendsto_of_tendsto
    ((((mb true false).mul (mb false true)).sqrt).sub
      ((mb true true).mul (mb false false)).sqrt).abs ((sw e f).mul (sw f e)).sqrt ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  obtain ⟨A,ha⟩ := M.exists_isBase
  let W i := (m x i:ℝ)
  have hW (i) : 0 ≤ W i := by unfold W; positivity
  have he (u v) := scale_mass M e f W x u v A ha
  have H (j k) := swap_scale M j k W x A ha
  have hp : 0 < x^A.ncard := by positivity
  unfold a
  rw [he,he,he,he,H,H,root_scale (mass_nonneg _ _ _ hW _ _) (mass_nonneg _ _ _ hW _ _) hp.le,
    root_scale (mass_nonneg _ _ _ hW _ _) (mass_nonneg _ _ _ hW _ _) hp.le,
    root_scale (swaps_nonneg _ _ _ hW) (swaps_nonneg _ _ _ hW) hp.le,
    ← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right ((⟨M,e,f,ne⟩ : Pair α).integral (m x)
    (fun i => Nat.succ_pos _)) hp.le

end Corr
