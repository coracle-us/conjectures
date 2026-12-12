import Weights
import Odds
import Mathlib.Algebra.Field.ZMod
/-!
The correlation constants of Huh, Schröter and Wang (JEMS, 2022).
We take the supremum over all finite labelled ground types in Type and all
positive real weights. A mark is eligible if some bases contain it and others
omit it. The two single-mark cells are then nonempty.
-/
open Finset Filter Topology
noncomputable section
namespace Corr
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] [Fintype α] in
def Varies (M : Matroid α) (e : α) :=
  (∃ A, M.IsBase A ∧ e ∈ A) ∧ (∃ B, M.IsBase B ∧ e ∉ B)

omit [DecidableEq α] [Fintype α] in
lemma single_mark {M : Matroid α} {e f : α} (hn : e ≠ f) (he : Varies M e) (hf : Varies M f) :
    ∃ B, M.IsBase B ∧ e ∈ B ∧ f ∉ B := by
  obtain ⟨A,hA,ha⟩ := he.1
  obtain ⟨B,hB,hb⟩ := hf.2
  by_cases h : f ∈ A
  · obtain ⟨y,⟨_,hy⟩,hc⟩ := hA.exchange_mem hB h hb
    exact ⟨_,hc,by simp [ha,hn],by simp [show f ≠ y by grind]⟩
  exact ⟨A,hA,ha,h⟩

def weightedOdds (M : Matroid α) (w : α → ℝ) (e f : α) : ℝ :=
  (mass M w e f true true * mass M w e f false false) /
    (mass M w e f true false * mass M w e f false true)

lemma varies_of_cells {M : Matroid α} {e f : α}
    (hp : 0 < cell M e f true false) (hq : 0 < cell M e f false true) :
    Varies M e ∧ Varies M f := by
  obtain ⟨P,hP⟩ := (card_pos.mp hp : (slice M e f true false).Nonempty)
  obtain ⟨Q,hQ⟩ := (card_pos.mp hq : (slice M e f false true).Nonempty)
  simp only [mem_slice,iff_true,Bool.false_eq_true,iff_false] at hP hQ
  exact ⟨⟨⟨_,hP.1,hP.2.1⟩,⟨_,hQ.1,hQ.2.1⟩⟩,⟨⟨_,hQ.1,hQ.2.2⟩,⟨_,hP.1,hP.2.2⟩⟩⟩

lemma denominator_pos {M : Matroid α} {e f : α} {w : α → ℝ}
    (hn : e ≠ f) (he : Varies M e) (hf : Varies M f) (hw : ∀ i, 0 < w i) :
    0 < mass M w e f true false * mass M w e f false true := by
  classical
  obtain ⟨A,hA,ha,ha'⟩ := single_mark hn he hf
  obtain ⟨B,hB,hb,hb'⟩ := single_mark hn.symm hf he
  have h1 : (slice M e f true false).Nonempty :=
    ⟨A.toFinset,by simp [mem_slice,hA,ha,ha']⟩
  have h2 : (slice M e f false true).Nonempty :=
    ⟨B.toFinset,by simp [mem_slice,hB,hb,hb']⟩
  exact mul_pos (sum_pos (fun _ _ => prod_pos fun i _ => hw i) h1)
    (sum_pos (fun _ _ => prod_pos fun i _ => hw i) h2)

/-- All finite weighted odds, with zero included to cover the empty case. -/
inductive Allowed : ℝ → Prop
  | zero : Allowed 0
  | mk {α : Type} [Fintype α] [DecidableEq α] (M : Matroid α) (w : α → ℝ) (e f : α)
      (hn : e ≠ f) (he : Varies M e) (hf : Varies M f) (hw : ∀ i, 0 < w i) :
      Allowed (weightedOdds M w e f)

/-- Odds of all finite configurations of linear forms over K. -/
inductive Over (K : Type) [Field K] : ℝ → Prop
  | zero : Over K 0
  | mk {α V : Type} [Fintype α] [DecidableEq α] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (M : Matroid α) (v : α → V →ₗ[K] K) (hv : Represents M v)
      (w : α → ℝ) (e f : α) (hn : e ≠ f) (he : Varies M e) (hf : Varies M f)
      (hw : ∀ i, 0 < w i) : Over K (weightedOdds M w e f)

def matroidConstant : ℝ := sSup {x | Allowed x}
def fieldConstant (K : Type) [Field K] : ℝ := sSup {x | Over K x}

lemma allowed_bound {x : ℝ} (h : Allowed x) : x ≤ (3+2*Real.sqrt 2)/4 := by
  cases h with
  | zero => positivity
  | mk M w e f hn he hf hw =>
    unfold weightedOdds
    apply (div_le_iff₀ (denominator_pos hn he hf hw)).mpr
    linarith only [weighted_correlation M e f hn w hw]

lemma bounded : BddAbove {x | Allowed x} :=
  ⟨_,fun _ h => allowed_bound h⟩

theorem matroid_upper : matroidConstant ≤ (3+2*Real.sqrt 2)/4 :=
  csSup_le (show {x | Allowed x}.Nonempty from ⟨0,.zero⟩) (fun _ h => allowed_bound h)

variable (K : Type) [Field K]

lemma over_allowed {x : ℝ} (h : Over K x) : Allowed x := by
  cases h with
  | zero => exact .zero
  | mk M _ _ w e f hn he hf hw => exact .mk M w e f hn he hf hw

lemma field_bounded : BddAbove {x | Over K x} :=
  bounded.mono fun _ h => over_allowed K h

lemma field_le_matroid : fieldConstant K ≤ matroidConstant :=
  csSup_le (show {x | Over K x}.Nonempty from ⟨0,.zero⟩)
    (fun _ h => le_csSup bounded (over_allowed K h))

theorem finite_field_upper [Fintype K] :
    fieldConstant K ≤ 1 / (factor (Fintype.card K))^2 := by
  apply csSup_le (show {x | Over K x}.Nonempty from ⟨0,.zero⟩)
  intro x hx
  have hp := factor_pos (Fintype.card K) (by exact_mod_cast Fintype.card_pos)
  change Over K x at hx
  cases hx with
  | zero => positivity
  | mk M _ hv w e f hn he hf hw =>
    unfold weightedOdds
    apply (div_le_div_iff₀ (denominator_pos hn he hf hw) (by positivity)).mpr
    linarith only [weighted_field M e f hv hn w hw]

lemma DW.tends : Tendsto (fun r : ℕ => value r) atTop (𝓝 (4/3)) := by
  have hi : Tendsto (fun r : ℕ => (r:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun r : ℕ => (4:ℝ)/(3+2*(r:ℝ)⁻¹+((r:ℝ)⁻¹)^2))
      atTop (𝓝 (4/(3+2*0+(0:ℝ)^2))) :=
    tendsto_const_nhds.div
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hi)).add (hi.pow 2)) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold value
  field_simp

theorem infinite_field_lower [Infinite K] : 4/3 ≤ fieldConstant K := by
  apply le_of_tendsto DW.tends
  filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
  obtain ⟨M,u,hu,hp,hq,he⟩ := DW.realize K r hr
  obtain ⟨hm,hn⟩ := varies_of_cells hp hq
  have heq : weightedOdds M (fun _ => 1) (DW.e r) (DW.f r) = DW.value r := by
    simp only [weightedOdds,mass_one]
    exact he
  rw [← heq]
  exact le_csSup (field_bounded K) (Over.mk M u hu _ _ _ (by simp [DW.e,DW.f]) hm hn
    (fun _ => one_pos))

theorem matroid_lower : 4/3 ≤ matroidConstant :=
  (infinite_field_lower ℝ).trans (field_le_matroid ℝ)

theorem interval : 4/3 ≤ matroidConstant ∧ matroidConstant ≤ (3+2*Real.sqrt 2)/4 :=
  ⟨matroid_lower,matroid_upper⟩

lemma small_factor (q : ℝ) (h₀ : 1 ≤ q) (h₁ : q ≤ 4) :
    1 / (factor q)^2 < 4/3 := by
  have hp := factor_pos q h₀
  have hq : 0 < q := by linarith
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hh := Real.sqrt_nonneg 2
  have h₃ : 0 ≤ 3-2*Real.sqrt 2 := by nlinarith
  have h₄ : 1/4 ≤ 1/q := one_div_le_one_div_of_le hq h₁
  have h₅ : factor 4 ≤ factor q := by
    unfold factor
    linarith only [mul_le_mul_of_nonneg_right h₄ h₃]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  have ha := (sq_le_sq₀ (factor_pos 4 (by norm_num)).le hp.le).mpr h₅
  have hb : (3:ℝ) < 4*(factor 4)^2 := by
    unfold factor
    nlinarith
  linarith only [ha,hb]

theorem small_field [Fintype K] (hq : Fintype.card K ≤ 4) :
    fieldConstant K < 4/3 :=
  (finite_field_upper K).trans_lt (small_factor _ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast hq))

/-- Huh–Schröter–Wang ask if the correlation constant depends on the field. -/
theorem field_dependence [Infinite K] : fieldConstant (ZMod 2) < fieldConstant K :=
  (small_field (ZMod 2) (by rw [ZMod.card]; decide)).trans_le (infinite_field_lower K)

end Corr
#print axioms Corr.interval
#print axioms Corr.finite_field_upper
#print axioms Corr.field_dependence
