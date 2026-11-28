import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20: Continuous 1D Truncated-Gaussian Mother Theorem (Theorem T6 & Lemma L11)

This file gives a complete, self-contained formalization of:
- **Lemma L11 (`invMills_second_deriv_pos`):** Strict convexity `λ''(x) > 0` of the Gaussian
  inverse Mills ratio `λ(x) = φ(x) / Φ(x)` for all `x ∈ ℝ`, via the 3 explicit integration-by-parts
  Gaussian moments `I_1, I_2, I_3` and strict positivity of
  `∫_{(-∞, x]} (x - t) (I_2(x) - (x - t) I_1(x))^2 φ(t) dt`.
- **Theorem T6 (`truncated_gaussian_mother`):** For every `m > 0` and `L ∈ ℝ` such that the
  exponentially tilted truncated Gaussian on `[L, ∞)` is centered
  (`∫ x in Ici L, x * exp (-m * x) * φ(x) = 0`),
  `∫ x in Ici L, exp (-2 * m * x) * φ(x) < ∫ x in Ici L, φ(x) < 1`.
-/

open MeasureTheory Set Filter Real
open scoped Topology

namespace GyiresConjecture20

/-! ## Section 1: Standard Gaussian PDF, CDF, and Inverse Mills Ratio -/

/-- Standard Gaussian density `φ(x) = (1 / √(2π)) * exp(-x^2 / 2)`. -/
noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

/-- Standard Gaussian CDF `Φ(x) = ∫ t in Iic x, φ(t)`. -/
noncomputable def stdGaussCdf (x : ℝ) : ℝ :=
  ∫ t in Iic x, stdGaussPdf t

/-- Inverse Mills ratio `λ(x) = φ(x) / Φ(x)`. -/
noncomputable def invMills (x : ℝ) : ℝ :=
  stdGaussPdf x / stdGaussCdf x

/-- First derivative formula `λ'(x) = -λ(x) (x + λ(x))`. -/
noncomputable def invMillsDeriv (x : ℝ) : ℝ :=
  -invMills x * (x + invMills x)

/-- Second derivative formula `λ''(x) = λ(x) (2 λ(x)^2 + 3 x λ(x) + x^2 - 1)`. -/
noncomputable def invMillsDeriv2 (x : ℝ) : ℝ :=
  invMills x * (2 * invMills x ^ 2 + 3 * x * invMills x + x ^ 2 - 1)

lemma stdGaussPdf_pos (x : ℝ) : 0 < stdGaussPdf x := by
  unfold stdGaussPdf
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma stdGaussPdf_nonneg (x : ℝ) : 0 ≤ stdGaussPdf x := (stdGaussPdf_pos x).le

lemma stdGaussPdf_neg (x : ℝ) : stdGaussPdf (-x) = stdGaussPdf x := by
  unfold stdGaussPdf; ring_nf

lemma continuous_stdGaussPdf : Continuous stdGaussPdf := by
  unfold stdGaussPdf
  fun_prop

lemma hasDerivAt_stdGaussPdf (x : ℝ) :
    HasDerivAt stdGaussPdf (-x * stdGaussPdf x) x := by
  unfold stdGaussPdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hsq.fun_neg).div_const (2 : ℝ)).congr_deriv (by ring)
  exact ((h1.exp).const_mul (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

lemma integrable_pow_mul_stdGaussPdf (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * stdGaussPdf t) := by
  have hbase : Integrable (fun t : ℝ => t ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hnorm : Integrable (fun t : ℝ => ‖t ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)‖) :=
    hbase.norm
  have hscaled : Integrable (fun t : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) * ‖t ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)‖) :=
    hnorm.const_mul _
  refine hscaled.mono' ?_ ?_
  · exact ((continuous_pow k).mul continuous_stdGaussPdf).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    unfold stdGaussPdf
    have hcoeff : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
    have hexp_eq : -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
    rw [hexp_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hcoeff, abs_of_pos (Real.exp_pos _)]
    have hpow_le : |t ^ k| ≤ |t ^ (k : ℝ)| := by
      rw [abs_pow]
      by_cases ht : 0 ≤ t
      · rw [Real.rpow_natCast, abs_pow, abs_of_nonneg ht]
      · push Not at ht
        rw [Real.rpow_natCast, abs_pow]
    nlinarith [mul_nonneg hcoeff (Real.exp_pos (-(1 / 2 : ℝ) * t ^ 2)).le]

lemma integrable_stdGaussPdf : Integrable stdGaussPdf := by
  simpa using integrable_pow_mul_stdGaussPdf 0

lemma integral_stdGaussPdf_univ : ∫ t : ℝ, stdGaussPdf t = 1 := by
  unfold stdGaussPdf
  rw [integral_const_mul]
  have h : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; ring_nf
  rw [h, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

lemma tendsto_pow_mul_stdGaussPdf_atBot (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * stdGaussPdf t) atBot (𝓝 0) := by
  have hneg : Tendsto (fun u : ℝ => (-u) ^ k * stdGaussPdf (-u)) atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num) (k : ℝ)
    have hexp0 : Tendsto (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    have hprod0 : Tendsto (fun u : ℝ => u ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
      ho.tendsto_zero_of_tendsto hexp0
    have hscaled : Tendsto (fun u : ℝ =>
        ((-1 : ℝ) ^ k * (1 / Real.sqrt (2 * Real.pi))) *
          (u ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) atTop (𝓝 0) := by
      simpa using hprod0.const_mul ((-1 : ℝ) ^ k * (1 / Real.sqrt (2 * Real.pi)))
    refine hscaled.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with u _
    rw [stdGaussPdf_neg]
    unfold stdGaussPdf
    rw [Real.rpow_natCast, neg_eq_neg_one_mul, mul_pow]
    have hsq : -(u ^ 2) / 2 = -(1 / 2 : ℝ) * u ^ 2 := by ring
    rw [hsq]
    ring
  have hcomp := hneg.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using hcomp

/-- Helper: positive integral lower bound on any unit interval `Ioc a (a + 1)` inside `S`. -/
private lemma setIntegral_pos_of_Ioc_subset {f : ℝ → ℝ} {S : Set ℝ} {a c : ℝ}
    (hS : MeasurableSet S) (hsub : Ioc a (a + 1) ⊆ S)
    (hf_int : IntegrableOn f S) (hf_nn : ∀ t ∈ S, 0 ≤ f t)
    (hc : 0 < c) (hfc : ∀ t ∈ Ioc a (a + 1), c ≤ f t) :
    0 < ∫ t in S, f t := by
  have h1 : ∫ _t in Ioc a (a + 1), c ≤ ∫ t in Ioc a (a + 1), f t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hf_int.mono_set hsub) measurableSet_Ioc hfc
  have h2 : ∫ t in Ioc a (a + 1), f t ≤ ∫ t in S, f t :=
    setIntegral_mono_set hf_int
      (ae_restrict_of_forall_mem hS hf_nn) (Eventually.of_forall hsub)
  have hconst : ∫ _t in Ioc a (a + 1), c = c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
    have hlen : (a + 1) - a = 1 := by ring
    rw [hlen, ENNReal.toReal_ofReal (by norm_num), one_mul]
  linarith

lemma stdGaussCdf_pos (x : ℝ) : 0 < stdGaussCdf x := by
  unfold stdGaussCdf
  let M := |x| + 1
  let c := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M ^ 2) / 2)
  have hc : 0 < c := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine setIntegral_pos_of_Ioc_subset (a := x - 1) (c := c) measurableSet_Iic
    (fun t ht => by simp only [mem_Ioc, mem_Iic] at ht ⊢; linarith)
    integrable_stdGaussPdf.integrableOn (fun t _ => stdGaussPdf_nonneg t) hc ?_
  intro t ht
  simp only [mem_Ioc] at ht
  have habs : |t| ≤ M := by
    rw [abs_le]
    have h1 := neg_abs_le x
    have h2 := le_abs_self x
    constructor <;> dsimp only [M] <;> linarith
  have hsq : t ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) habs 2
  unfold stdGaussPdf
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

lemma stdGaussCdf_lt_one (x : ℝ) : stdGaussCdf x < 1 := by
  have hunion : Iic x ∪ Ioi x = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic x) (Ioi x) := Iic_disjoint_Ioi le_rfl
  have hsum : stdGaussCdf x + ∫ t in Ioi x, stdGaussPdf t = 1 := by
    unfold stdGaussCdf
    rw [← setIntegral_union hdisj measurableSet_Ioi
      integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
      hunion, setIntegral_univ, integral_stdGaussPdf_univ]
  let M := |x| + 1
  let c := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M ^ 2) / 2)
  have hc : 0 < c := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have htail_pos : 0 < ∫ t in Ioi x, stdGaussPdf t := by
    refine setIntegral_pos_of_Ioc_subset (a := x) (c := c) measurableSet_Ioi
      (fun t ht => by simp only [mem_Ioc, mem_Ioi] at ht ⊢; linarith)
      integrable_stdGaussPdf.integrableOn (fun t _ => stdGaussPdf_nonneg t) hc ?_
    intro t ht
    simp only [mem_Ioc] at ht
    have habs : |t| ≤ M := by
      rw [abs_le]
      have h1 := neg_abs_le x
      have h2 := le_abs_self x
      constructor <;> dsimp only [M] <;> linarith
    have hsq : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    unfold stdGaussPdf
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  linarith

lemma invMills_pos (x : ℝ) : 0 < invMills x :=
  div_pos (stdGaussPdf_pos x) (stdGaussCdf_pos x)

lemma hasDerivAt_stdGaussCdf (x : ℝ) : HasDerivAt stdGaussCdf (stdGaussPdf x) x := by
  have heq : stdGaussCdf = fun y => stdGaussCdf 0 + ∫ t in (0 : ℝ)..y, stdGaussPdf t := by
    funext y
    unfold stdGaussCdf
    rcases le_total 0 y with hy | hy
    · rw [intervalIntegral.integral_of_le hy]
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 y) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by
          simp only [mem_Iic, mem_Ioc] at ht1 ht2; linarith
      have hunion : Iic (0 : ℝ) ∪ Ioc 0 y = Iic y := Iic_union_Ioc_eq_Iic hy
      rw [← setIntegral_union hdisj measurableSet_Ioc
        integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn, hunion]
    · rw [intervalIntegral.integral_of_ge hy]
      have hdisj : Disjoint (Iic y) (Ioc y 0) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by
          simp only [mem_Iic, mem_Ioc] at ht1 ht2; linarith
      have hunion : Iic y ∪ Ioc y 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic hy
      have hsum : (∫ t in Iic y, stdGaussPdf t) + (∫ t in Ioc y 0, stdGaussPdf t) =
          ∫ t in Iic (0 : ℝ), stdGaussPdf t := by
        rw [← setIntegral_union hdisj measurableSet_Ioc
          integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn, hunion]
      linarith
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, stdGaussPdf t) (stdGaussPdf x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_stdGaussPdf.intervalIntegrable 0 x)
      (continuous_stdGaussPdf.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_stdGaussPdf.continuousAt
  simpa using h1.const_add (stdGaussCdf 0)

lemma hasDerivAt_invMills (x : ℝ) : HasDerivAt invMills (invMillsDeriv x) x := by
  have h := (hasDerivAt_stdGaussPdf x).fun_div (hasDerivAt_stdGaussCdf x) (stdGaussCdf_pos x).ne'
  refine h.congr_deriv ?_
  unfold invMillsDeriv invMills
  have hne : stdGaussCdf x ≠ 0 := (stdGaussCdf_pos x).ne'
  field_simp [hne]
  ring

lemma hasDerivAt_invMillsDeriv (x : ℝ) : HasDerivAt invMillsDeriv (invMillsDeriv2 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -invMills y) (-invMillsDeriv x) x :=
    (hasDerivAt_invMills x).fun_neg
  have h2 : HasDerivAt (fun y : ℝ => y + invMills y) (1 + invMillsDeriv x) x :=
    (hasDerivAt_id x).fun_add (hasDerivAt_invMills x)
  exact (h1.fun_mul h2).congr_deriv (by unfold invMillsDeriv2 invMillsDeriv; ring)

/-! ## Section 2: Lemma L11 — Strict Convexity of the Inverse Mills Ratio (`λ''(x) > 0`) -/

private lemma integral_Iic_mul_stdGaussPdf (x : ℝ) :
    ∫ t in Iic x, t * stdGaussPdf t = -stdGaussPdf x := by
  have hderiv : ∀ t ∈ Iic x, HasDerivAt (fun u => -stdGaussPdf u) (t * stdGaussPdf t) t :=
    fun t _ => (hasDerivAt_stdGaussPdf t).fun_neg.congr_deriv (by ring)
  have htend : Tendsto (fun u => -stdGaussPdf u) atBot (𝓝 0) := by
    have h0 := tendsto_pow_mul_stdGaussPdf_atBot 0
    simpa using h0.neg
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_pow_mul_stdGaussPdf 1 |>.integrableOn.congr_fun (fun t _ => by simp) measurableSet_Iic)
    htend
  simpa using h

private lemma integral_Iic_sq_mul_stdGaussPdf (x : ℝ) :
    ∫ t in Iic x, t ^ 2 * stdGaussPdf t = stdGaussCdf x - x * stdGaussPdf x := by
  have hderiv : ∀ t ∈ Iic x,
      HasDerivAt (fun u => -u * stdGaussPdf u) ((t ^ 2 - 1) * stdGaussPdf t) t :=
    fun t _ => (((hasDerivAt_id t).fun_neg).fun_mul (hasDerivAt_stdGaussPdf t)).congr_deriv
      (by dsimp only [id]; ring)
  have htend : Tendsto (fun u => -u * stdGaussPdf u) atBot (𝓝 0) := by
    have h1 := tendsto_pow_mul_stdGaussPdf_atBot 1
    simpa [neg_mul] using h1.neg
  have hint : IntegrableOn (fun t : ℝ => (t ^ 2 - 1) * stdGaussPdf t) (Iic x) := by
    have hsub : Integrable (fun t : ℝ => t ^ 2 * stdGaussPdf t - stdGaussPdf t) :=
      (integrable_pow_mul_stdGaussPdf 2).sub integrable_stdGaussPdf
    exact hsub.integrableOn.congr_fun (fun t _ => by ring) measurableSet_Iic
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hsplit : ∫ t in Iic x, (t ^ 2 - 1) * stdGaussPdf t =
      (∫ t in Iic x, t ^ 2 * stdGaussPdf t) - stdGaussCdf x := by
    unfold stdGaussCdf
    rw [← integral_sub (integrable_pow_mul_stdGaussPdf 2).integrableOn
      integrable_stdGaussPdf.integrableOn]
    exact setIntegral_congr_fun measurableSet_Iic fun t _ => by ring
  rw [hsplit] at h
  linarith

private lemma integral_Iic_cube_mul_stdGaussPdf (x : ℝ) :
    ∫ t in Iic x, t ^ 3 * stdGaussPdf t = -(x ^ 2 + 2) * stdGaussPdf x := by
  have hderiv : ∀ t ∈ Iic x,
      HasDerivAt (fun u => -(u ^ 2 + 2) * stdGaussPdf u) (t ^ 3 * stdGaussPdf t) t := by
    intro t _
    have hpoly : HasDerivAt (fun u : ℝ => -(u ^ 2 + 2)) (-2 * t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact ((hsq.add_const (2 : ℝ)).fun_neg).congr_deriv (by ring)
    exact (hpoly.fun_mul (hasDerivAt_stdGaussPdf t)).congr_deriv (by ring)
  have htend : Tendsto (fun u => -(u ^ 2 + 2) * stdGaussPdf u) atBot (𝓝 0) := by
    have h2 := tendsto_pow_mul_stdGaussPdf_atBot 2
    have h0 := tendsto_pow_mul_stdGaussPdf_atBot 0
    have hsum : Tendsto (fun u => -(u ^ 2 * stdGaussPdf u + 2 * (u ^ 0 * stdGaussPdf u)))
        atBot (𝓝 0) := by
      simpa using (h2.add (h0.const_mul 2)).neg
    refine hsum.congr fun u => by ring
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_pow_mul_stdGaussPdf 3).integrableOn htend
  simpa using h

/-- Lemma L11: Strict convexity of the Gaussian inverse Mills ratio: `λ''(x) > 0` for all `x ∈ ℝ`. -/
theorem invMills_second_deriv_pos (x : ℝ) : 0 < invMillsDeriv2 x := by
  let I1 : ℝ := ∫ t in Iic x, (x - t) * stdGaussPdf t
  let I2 : ℝ := ∫ t in Iic x, (x - t) ^ 2 * stdGaussPdf t
  let I3 : ℝ := ∫ t in Iic x, (x - t) ^ 3 * stdGaussPdf t
  have hi0 : IntegrableOn stdGaussPdf (Iic x) := integrable_stdGaussPdf.integrableOn
  have hi1 : IntegrableOn (fun t : ℝ => t * stdGaussPdf t) (Iic x) :=
    (integrable_pow_mul_stdGaussPdf 1).integrableOn.congr_fun (fun t _ => by simp) measurableSet_Iic
  have hi2 : IntegrableOn (fun t : ℝ => t ^ 2 * stdGaussPdf t) (Iic x) :=
    (integrable_pow_mul_stdGaussPdf 2).integrableOn
  have hi3 : IntegrableOn (fun t : ℝ => t ^ 3 * stdGaussPdf t) (Iic x) :=
    (integrable_pow_mul_stdGaussPdf 3).integrableOn
  have hI1_pre : IntegrableOn (fun t : ℝ => x * stdGaussPdf t - t * stdGaussPdf t) (Iic x) :=
    (hi0.const_mul x).sub hi1
  have hI1_int : IntegrableOn (fun t : ℝ => (x - t) * stdGaussPdf t) (Iic x) :=
    hI1_pre.congr_fun (fun t _ => by ring) measurableSet_Iic
  have hI2_pre1 : IntegrableOn
      (fun t : ℝ => x ^ 2 * stdGaussPdf t - (2 * x) * (t * stdGaussPdf t)) (Iic x) :=
    (hi0.const_mul (x ^ 2)).sub (hi1.const_mul (2 * x))
  have hI2_pre2 : IntegrableOn
      (fun t : ℝ => (x ^ 2 * stdGaussPdf t - (2 * x) * (t * stdGaussPdf t)) +
        t ^ 2 * stdGaussPdf t) (Iic x) :=
    hI2_pre1.add hi2
  have hI2_int : IntegrableOn (fun t : ℝ => (x - t) ^ 2 * stdGaussPdf t) (Iic x) :=
    hI2_pre2.congr_fun (fun t _ => by ring) measurableSet_Iic
  have hI3_pre1 : IntegrableOn
      (fun t : ℝ => x ^ 3 * stdGaussPdf t - (3 * x ^ 2) * (t * stdGaussPdf t)) (Iic x) :=
    (hi0.const_mul (x ^ 3)).sub (hi1.const_mul (3 * x ^ 2))
  have hI3_pre2 : IntegrableOn
      (fun t : ℝ => (x ^ 3 * stdGaussPdf t - (3 * x ^ 2) * (t * stdGaussPdf t)) +
        (3 * x) * (t ^ 2 * stdGaussPdf t)) (Iic x) :=
    hI3_pre1.add (hi2.const_mul (3 * x))
  have hI3_pre3 : IntegrableOn
      (fun t : ℝ => ((x ^ 3 * stdGaussPdf t - (3 * x ^ 2) * (t * stdGaussPdf t)) +
        (3 * x) * (t ^ 2 * stdGaussPdf t)) - t ^ 3 * stdGaussPdf t) (Iic x) :=
    hI3_pre2.sub hi3
  have hI3_int : IntegrableOn (fun t : ℝ => (x - t) ^ 3 * stdGaussPdf t) (Iic x) :=
    hI3_pre3.congr_fun (fun t _ => by ring) measurableSet_Iic
  -- Evaluate `I1, I2, I3` in closed form via integration by parts.
  have hI1_val : I1 = x * stdGaussCdf x + stdGaussPdf x := by
    have hfun : (fun t : ℝ => (x - t) * stdGaussPdf t) =
        fun t => x * stdGaussPdf t - t * stdGaussPdf t := by ext t; ring
    dsimp only [I1]
    rw [hfun, integral_sub (hi0.const_mul x) hi1, integral_const_mul,
      integral_Iic_mul_stdGaussPdf]
    unfold stdGaussCdf; ring
  have hI2_val : I2 = (x ^ 2 + 1) * stdGaussCdf x + x * stdGaussPdf x := by
    have hfun : (fun t : ℝ => (x - t) ^ 2 * stdGaussPdf t) =
        fun t => (x ^ 2 * stdGaussPdf t - (2 * x) * (t * stdGaussPdf t)) +
          t ^ 2 * stdGaussPdf t := by ext t; ring
    dsimp only [I2]
    rw [hfun, integral_add hI2_pre1 hi2,
      integral_sub (hi0.const_mul (x ^ 2)) (hi1.const_mul (2 * x)),
      integral_const_mul, integral_const_mul,
      integral_Iic_mul_stdGaussPdf, integral_Iic_sq_mul_stdGaussPdf]
    unfold stdGaussCdf; ring
  have hI3_val : I3 = (x ^ 3 + 3 * x) * stdGaussCdf x + (x ^ 2 + 2) * stdGaussPdf x := by
    have hfun : (fun t : ℝ => (x - t) ^ 3 * stdGaussPdf t) =
        fun t => ((x ^ 3 * stdGaussPdf t - (3 * x ^ 2) * (t * stdGaussPdf t)) +
          (3 * x) * (t ^ 2 * stdGaussPdf t)) - t ^ 3 * stdGaussPdf t := by ext t; ring
    dsimp only [I3]
    rw [hfun, integral_sub hI3_pre2 hi3,
      integral_add hI3_pre1 (hi2.const_mul (3 * x)),
      integral_sub (hi0.const_mul (x ^ 3)) (hi1.const_mul (3 * x ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Iic_mul_stdGaussPdf, integral_Iic_sq_mul_stdGaussPdf,
      integral_Iic_cube_mul_stdGaussPdf]
    unfold stdGaussCdf; ring
  -- Positivity of `I1` and `I2` (lower bound on `Ioc (x - 2) (x - 1)`).
  have hI1_pos : 0 < I1 := by
    let M := |x| + 2
    let c := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M ^ 2) / 2)
    have hc : 0 < c := by
      have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      positivity
    refine setIntegral_pos_of_Ioc_subset (a := x - 2) (c := c) measurableSet_Iic
      (fun t ht => by simp only [mem_Ioc, mem_Iic] at ht ⊢; linarith)
      hI1_int (fun t ht => mul_nonneg (sub_nonneg.mpr ht) (stdGaussPdf_nonneg t)) hc ?_
    intro t ht
    simp only [mem_Ioc] at ht
    have hxt : 1 ≤ x - t := by linarith
    have habs : |t| ≤ M := by
      rw [abs_le]; have := neg_abs_le x; have := le_abs_self x
      constructor <;> dsimp only [M] <;> linarith
    have hsq : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    have hpdf : c ≤ stdGaussPdf t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    nlinarith
  have hI2_nn : 0 ≤ I2 :=
    setIntegral_nonneg measurableSet_Iic fun t _ =>
      mul_nonneg (sq_nonneg _) (stdGaussPdf_nonneg t)
  -- Strict Cauchy-Schwarz via `∫ (x - t) * (I2 - (x - t) * I1)^2 * φ(t) > 0`.
  let g : ℝ → ℝ := fun t => (x - t) * (I2 - (x - t) * I1) ^ 2 * stdGaussPdf t
  have hg_eq : g = fun t =>
      (I2 ^ 2 * ((x - t) * stdGaussPdf t) -
        (2 * I1 * I2) * ((x - t) ^ 2 * stdGaussPdf t)) +
      I1 ^ 2 * ((x - t) ^ 3 * stdGaussPdf t) := by
    ext t; dsimp only [g]; ring
  have hg_pre1 : IntegrableOn
      (fun t : ℝ => I2 ^ 2 * ((x - t) * stdGaussPdf t) -
        (2 * I1 * I2) * ((x - t) ^ 2 * stdGaussPdf t)) (Iic x) :=
    (hI1_int.const_mul (I2 ^ 2)).sub (hI2_int.const_mul (2 * I1 * I2))
  have hg_int : IntegrableOn g (Iic x) := by
    rw [hg_eq]
    exact hg_pre1.add (hI3_int.const_mul (I1 ^ 2))
  have hg_eval : ∫ t in Iic x, g t = I1 * (I1 * I3 - I2 ^ 2) := by
    rw [hg_eq]
    dsimp only
    rw [integral_add hg_pre1 (hI3_int.const_mul (I1 ^ 2)),
      integral_sub (hI1_int.const_mul (I2 ^ 2)) (hI2_int.const_mul (2 * I1 * I2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [I1, I2, I3]
    ring
  have hg_pos : 0 < ∫ t in Iic x, g t := by
    let u0 := I2 / I1 + 1
    have hu0_pos : 0 < u0 := by
      have : 0 ≤ I2 / I1 := div_nonneg hI2_nn hI1_pos.le
      dsimp only [u0]; linarith
    let a := x - u0 - 1
    let M := |x| + u0 + 1
    let cpdf := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M ^ 2) / 2)
    have hcpdf : 0 < cpdf := by
      have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      positivity
    let c := u0 * I1 ^ 2 * cpdf
    have hc : 0 < c := by positivity
    refine setIntegral_pos_of_Ioc_subset (a := a) (c := c) measurableSet_Iic
      (fun t ht => by simp only [mem_Ioc, mem_Iic] at ht ⊢; dsimp only [a] at ht; linarith)
      hg_int (fun t ht => mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
        (stdGaussPdf_nonneg t)) hc ?_
    intro t ht
    simp only [mem_Ioc] at ht
    have hxt_ge : u0 ≤ x - t := by dsimp only [a] at ht; linarith
    have hdiff_ge : I1 ≤ (x - t) * I1 - I2 := by
      have h1 : u0 * I1 ≤ (x - t) * I1 := mul_le_mul_of_nonneg_right hxt_ge hI1_pos.le
      have h2 : u0 * I1 = I2 + I1 := by dsimp only [u0]; field_simp [hI1_pos.ne']
      linarith
    have hsq_ge : I1 ^ 2 ≤ (I2 - (x - t) * I1) ^ 2 := by
      have heq : (I2 - (x - t) * I1) ^ 2 = ((x - t) * I1 - I2) ^ 2 := by ring
      rw [heq]
      exact pow_le_pow_left₀ hI1_pos.le hdiff_ge 2
    have habs : |t| ≤ M := by
      rw [abs_le]; have := neg_abs_le x; have := le_abs_self x
      constructor <;> dsimp only [M, a] at ht ⊢ <;> linarith
    have hsqM : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    have hpdf : cpdf ≤ stdGaussPdf t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    dsimp only [g, c]
    have h1 : u0 * I1 ^ 2 ≤ (x - t) * (I2 - (x - t) * I1) ^ 2 :=
      mul_le_mul hxt_ge hsq_ge (sq_nonneg I1) (by linarith)
    exact mul_le_mul h1 hpdf hcpdf.le (mul_nonneg (by linarith) (sq_nonneg _))
  have hCS : 0 < I1 * I3 - I2 ^ 2 := by
    rw [hg_eval] at hg_pos
    nlinarith
  have hpoly : 0 < 2 * invMills x ^ 2 + 3 * x * invMills x + x ^ 2 - 1 := by
    have hPhi := stdGaussCdf_pos x
    have hid : (I1 * I3 - I2 ^ 2) / (stdGaussCdf x) ^ 2 =
        2 * invMills x ^ 2 + 3 * x * invMills x + x ^ 2 - 1 := by
      rw [hI1_val, hI2_val, hI3_val]
      unfold invMills
      field_simp [hPhi.ne']
      ring
    rw [← hid]
    exact div_pos hCS (pow_pos hPhi 2)
  unfold invMillsDeriv2
  exact mul_pos (invMills_pos x) hpoly

/-! ## Section 3: Theorem T6 — Continuous 1D Truncated-Gaussian Mother Inequality -/

/-- Helper: translation invariance of Lebesgue integral on `[L, ∞)`. -/
private lemma integral_Ici_comp_add_right (f : ℝ → ℝ) (L a : ℝ) :
    ∫ x in Ici L, f (x + a) = ∫ y in Ici (L + a), f y := by
  have hEmb : MeasurableEmbedding (fun x : ℝ => x + a) :=
    (Homeomorph.addRight a).measurableEmbedding
  have h := hEmb.setIntegral_map (μ := (volume : Measure ℝ)) f (Ici (L + a))
  rw [map_add_right_eq_self (volume : Measure ℝ) a] at h
  have hpre : (fun x : ℝ => x + a) ⁻¹' Ici (L + a) = Ici L := by
    ext x; simp
  rw [hpre] at h
  exact h.symm

/-- Exact change-of-variables evaluation of the exponentially tilted truncated Gaussian integral:
`∫ x in Ici L, exp (-a * x) * φ(x) = exp (a^2 / 2) * Φ(-L - a)`. -/
lemma integral_Ici_exp_mul_stdGaussPdf (L a : ℝ) :
    ∫ x in Ici L, Real.exp (-a * x) * stdGaussPdf x =
      Real.exp (a ^ 2 / 2) * stdGaussCdf (-L - a) := by
  have hcomplete : (fun x : ℝ => Real.exp (-a * x) * stdGaussPdf x) =
      fun x => Real.exp (a ^ 2 / 2) * stdGaussPdf (x + a) := by
    ext x
    unfold stdGaussPdf
    have h1 : Real.exp (-a * x) * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)) =
        (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-a * x) * Real.exp (-(x ^ 2) / 2)) := by ring
    have h2 : Real.exp (a ^ 2 / 2) * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((x + a) ^ 2) / 2)) =
        (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (a ^ 2 / 2) * Real.exp (-((x + a) ^ 2) / 2)) := by
      ring
    rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hcomplete, integral_const_mul]
  congr 1
  -- Substitute `y = x + a`, then `t = -y`.
  rw [integral_Ici_comp_add_right stdGaussPdf L a]
  have hneg : ∫ y in Ici (L + a), stdGaussPdf y = ∫ t in Iic (-(L + a)), stdGaussPdf t := by
    have h := integral_comp_neg_Iic (-(L + a)) stdGaussPdf
    simp only [neg_neg, stdGaussPdf_neg] at h
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi] at h
    exact h.symm
  rw [hneg]
  unfold stdGaussCdf
  have heq : -(L + a) = -L - a := by ring
  rw [heq]

/-- Exact evaluation of the first moment of the tilted truncated Gaussian:
`∫ x in Ici L, x * exp (-m * x) * φ(x) = exp (m^2 / 2) * (φ(-L - m) - m * Φ(-L - m))`. -/
lemma integral_Ici_mul_exp_mul_stdGaussPdf (L m : ℝ) :
    ∫ x in Ici L, x * Real.exp (-m * x) * stdGaussPdf x =
      Real.exp (m ^ 2 / 2) * (stdGaussPdf (-L - m) - m * stdGaussCdf (-L - m)) := by
  have hcomplete : (fun x : ℝ => x * Real.exp (-m * x) * stdGaussPdf x) =
      fun x => Real.exp (m ^ 2 / 2) * (x * stdGaussPdf (x + m)) := by
    ext x
    unfold stdGaussPdf
    have h1 : x * Real.exp (-m * x) * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)) =
        x * (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-m * x) * Real.exp (-(x ^ 2) / 2)) := by ring
    have h2 : Real.exp (m ^ 2 / 2) *
        (x * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((x + m) ^ 2) / 2))) =
        x * (1 / Real.sqrt (2 * Real.pi)) *
          (Real.exp (m ^ 2 / 2) * Real.exp (-((x + m) ^ 2) / 2)) := by ring
    rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hcomplete, integral_const_mul]
  congr 1
  -- Substitute `y = x + m` (`x = y - m`), then `t = -y`.
  have hshift : ∫ x in Ici L, x * stdGaussPdf (x + m) =
      ∫ y in Ici (L + m), (y - m) * stdGaussPdf y := by
    have h := integral_Ici_comp_add_right (fun y => (y - m) * stdGaussPdf y) L m
    simpa [add_sub_cancel_right] using h
  rw [hshift]
  have hneg : ∫ y in Ici (L + m), (y - m) * stdGaussPdf y =
      ∫ t in Iic (-L - m), (-t - m) * stdGaussPdf t := by
    have h := integral_comp_neg_Iic (-L - m) (fun y => (y - m) * stdGaussPdf y)
    have hneg_eq : -(-L - m) = L + m := by ring
    rw [hneg_eq, ← MeasureTheory.integral_Ici_eq_integral_Ioi] at h
    simpa [stdGaussPdf_neg] using h.symm
  rw [hneg]
  have hi1 : IntegrableOn (fun t : ℝ => t * stdGaussPdf t) (Iic (-L - m)) :=
    (integrable_pow_mul_stdGaussPdf 1).integrableOn.congr_fun (fun t _ => by simp) measurableSet_Iic
  have hi1_neg : IntegrableOn (fun t : ℝ => -(t * stdGaussPdf t)) (Iic (-L - m)) := hi1.neg
  have hi0 : IntegrableOn stdGaussPdf (Iic (-L - m)) := integrable_stdGaussPdf.integrableOn
  have hfun : (fun t : ℝ => (-t - m) * stdGaussPdf t) =
      fun t => -(t * stdGaussPdf t) - m * stdGaussPdf t := by ext t; ring
  rw [hfun, integral_sub hi1_neg (hi0.const_mul m), integral_neg, integral_const_mul,
    integral_Iic_mul_stdGaussPdf]
  unfold stdGaussCdf
  ring

/-- Theorem T6 (Continuous 1D Truncated-Gaussian Mother Inequality):
If `m > 0` and the exponentially tilted Gaussian on `[L, ∞)` is centered, then
`∫ x in Ici L, exp (-2 * m * x) * φ(x) < ∫ x in Ici L, φ(x) < 1`. -/
theorem truncated_gaussian_mother {m L : ℝ} (hm : 0 < m)
    (hcenter : ∫ x in Ici L, x * Real.exp (-m * x) * stdGaussPdf x = 0) :
    (∫ x in Ici L, Real.exp (-2 * m * x) * stdGaussPdf x) < (∫ x in Ici L, stdGaussPdf x) ∧
      (∫ x in Ici L, stdGaussPdf x) < 1 := by
  -- Step 1: Centering implies `invMills (-L - m) = m`.
  have hcenter' := integral_Ici_mul_exp_mul_stdGaussPdf L m
  rw [hcenter] at hcenter'
  have hdiff0 : stdGaussPdf (-L - m) - m * stdGaussCdf (-L - m) = 0 :=
    (mul_eq_zero.mp hcenter'.symm).resolve_left (Real.exp_pos _).ne'
  have hlam1 : invMills (-L - m) = m := by
    unfold invMills
    rw [div_eq_iff (stdGaussCdf_pos _).ne']
    linarith
  -- Step 2: Log-Laplace transform `Λ(s) = (1/2) s^2 m^2 + log (Φ (-L - s m))` and its 3 derivatives.
  let Λ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s ^ 2 * m ^ 2 + Real.log (stdGaussCdf (-L - s * m))
  let Λ1 : ℝ → ℝ := fun s => s * m ^ 2 - m * invMills (-L - s * m)
  let Λ2 : ℝ → ℝ := fun s => m ^ 2 + m ^ 2 * invMillsDeriv (-L - s * m)
  let Λ3 : ℝ → ℝ := fun s => -(m ^ 3) * invMillsDeriv2 (-L - s * m)
  have harg (s : ℝ) : HasDerivAt (fun u : ℝ => -L - u * m) (-m) s := by
    have h1 : HasDerivAt (fun u : ℝ => u * m) m s :=
      ((hasDerivAt_id s).mul_const m).congr_deriv (by ring)
    exact ((hasDerivAt_const s (-L)).fun_sub h1).congr_deriv (by ring)
  have hΛ_deriv (s : ℝ) : HasDerivAt Λ (Λ1 s) s := by
    have hquad : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 * m ^ 2) (s * m ^ 2) s := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact ((hsq.const_mul (1 / 2 : ℝ)).mul_const (m ^ 2)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (stdGaussCdf (-L - u * m)))
        (-m * invMills (-L - s * m)) s := by
      have hcdf := (hasDerivAt_stdGaussCdf (-L - s * m)).comp s (harg s)
      exact (hcdf.log (stdGaussCdf_pos (-L - s * m)).ne').congr_deriv
        (by unfold invMills; simp only [Function.comp_apply]; ring)
    exact (hquad.fun_add hlog).congr_deriv (by dsimp only [Λ1]; ring)
  have hΛ1_deriv (s : ℝ) : HasDerivAt Λ1 (Λ2 s) s := by
    have hlin : HasDerivAt (fun u : ℝ => u * m ^ 2) (m ^ 2) s :=
      ((hasDerivAt_id s).mul_const (m ^ 2)).congr_deriv (by ring)
    have hcomp := ((hasDerivAt_invMills (-L - s * m)).comp s (harg s)).const_mul m
    exact (hlin.fun_sub hcomp).congr_deriv (by dsimp only [Λ2]; ring)
  have hΛ2_deriv (s : ℝ) : HasDerivAt Λ2 (Λ3 s) s := by
    have hcomp := ((hasDerivAt_invMillsDeriv (-L - s * m)).comp s (harg s)).const_mul (m ^ 2)
    exact ((hasDerivAt_const s (m ^ 2)).fun_add hcomp).congr_deriv (by dsimp only [Λ3]; ring)
  have hΛ3_neg (s : ℝ) : Λ3 s < 0 := by
    dsimp only [Λ3]
    have hpos := invMills_second_deriv_pos (-L - s * m)
    have hm3 : 0 < m ^ 3 := pow_pos hm 3
    nlinarith
  have hΛ1_at1 : Λ1 1 = 0 := by
    dsimp only [Λ1]
    have : -L - 1 * m = -L - m := by ring
    rw [this, hlam1]; ring
  -- Step 3: `Λ2` is strictly decreasing (by MVT on `Λ2`), so `g(t) = Λ1(1 + t) + Λ1(1 - t) < 0` for `t > 0`.
  have hΛ2_anti : ∀ a b : ℝ, a < b → Λ2 b < Λ2 a := by
    intro a b hab
    have hcont : ContinuousOn Λ2 (Icc a b) :=
      fun s _ => (hΛ2_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Λ2 Λ3 hab hcont (fun s _ => hΛ2_deriv s)
    have hneg := hΛ3_neg c
    rw [hc, div_lt_iff₀ (sub_pos.mpr hab)] at hneg
    linarith
  let g : ℝ → ℝ := fun t => Λ1 (1 + t) + Λ1 (1 - t)
  have hg_deriv (t : ℝ) : HasDerivAt g (Λ2 (1 + t) - Λ2 (1 - t)) t := by
    have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h1 : HasDerivAt (fun u : ℝ => Λ1 (1 + u)) (Λ2 (1 + t)) t :=
      ((hΛ1_deriv (1 + t)).comp t ha).congr_deriv (by ring)
    have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Λ1 (1 - u)) (-Λ2 (1 - t)) t :=
      ((hΛ1_deriv (1 - t)).comp t hb).congr_deriv (by ring)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hg_neg : ∀ t : ℝ, 0 < t → g t < 0 := by
    intro t ht
    have hcont : ContinuousOn g (Icc 0 t) :=
      fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
    obtain ⟨c, hcIoo, hc⟩ := exists_hasDerivAt_eq_slope g (fun u => Λ2 (1 + u) - Λ2 (1 - u))
      ht hcont (fun u _ => hg_deriv u)
    have hlt : Λ2 (1 + c) < Λ2 (1 - c) := hΛ2_anti (1 - c) (1 + c) (by linarith [hcIoo.1])
    have hg0 : g 0 = 0 := by dsimp only [g]; simp [hΛ1_at1]
    rw [hg0, sub_zero, sub_zero] at hc
    have hdiv : g t / t < 0 := by linarith
    rw [div_lt_iff₀ ht] at hdiv
    linarith
  -- Step 4: Apply MVT to `h(t) = Λ(1 + t) - Λ(1 - t)` on `[0, 1]` to get `Λ(2) < Λ(0)`.
  let h : ℝ → ℝ := fun t => Λ (1 + t) - Λ (1 - t)
  have hh_deriv (t : ℝ) : HasDerivAt h (g t) t := by
    have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h1 : HasDerivAt (fun u : ℝ => Λ (1 + u)) (Λ1 (1 + t)) t :=
      ((hΛ_deriv (1 + t)).comp t ha).congr_deriv (by ring)
    have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Λ (1 - u)) (-Λ1 (1 - t)) t :=
      ((hΛ_deriv (1 - t)).comp t hb).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by dsimp only [g]; ring)
  have hΛ_lt : Λ 2 < Λ 0 := by
    have hcont : ContinuousOn h (Icc 0 1) :=
      fun u _ => (hh_deriv u).continuousAt.continuousWithinAt
    obtain ⟨c, hcIoo, hc⟩ := exists_hasDerivAt_eq_slope h g zero_lt_one hcont (fun u _ => hh_deriv u)
    have hh0 : h 0 = 0 := by dsimp only [h]; simp
    have hh1 : h 1 = Λ 2 - Λ 0 := by dsimp only [h]; norm_num
    rw [hh0, hh1, sub_zero, sub_zero, div_one] at hc
    linarith [hg_neg c hcIoo.1]
  -- Step 5: Exponentiate `Λ(2) < Λ(0)` and conclude.
  have hexp2 : Real.exp (Λ 2) = ∫ x in Ici L, Real.exp (-2 * m * x) * stdGaussPdf x := by
    dsimp only [Λ]
    rw [Real.exp_add, Real.exp_log (stdGaussCdf_pos _)]
    have h := integral_Ici_exp_mul_stdGaussPdf L (2 * m)
    have h1 : (fun x : ℝ => Real.exp (-(2 * m) * x) * stdGaussPdf x) =
        fun x => Real.exp (-2 * m * x) * stdGaussPdf x := by ext x; ring_nf
    rw [h1] at h
    rw [h]
    congr 1
    congr 1; ring
  have hexp0 : Real.exp (Λ 0) = ∫ x in Ici L, stdGaussPdf x := by
    dsimp only [Λ]
    have h0 := integral_Ici_exp_mul_stdGaussPdf L 0
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, sub_zero] at h0
    rw [show (1 / 2 : ℝ) * 0 ^ 2 * m ^ 2 = 0 by ring, zero_add,
      show -L - 0 * m = -L by ring, Real.exp_log (stdGaussCdf_pos (-L))]
    exact h0.symm
  have hlt1 : (∫ x in Ici L, Real.exp (-2 * m * x) * stdGaussPdf x) <
      (∫ x in Ici L, stdGaussPdf x) := by
    rw [← hexp2, ← hexp0]
    exact Real.exp_lt_exp.mpr hΛ_lt
  have hlt2 : (∫ x in Ici L, stdGaussPdf x) < 1 := by
    have h0 := integral_Ici_exp_mul_stdGaussPdf L 0
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, sub_zero] at h0
    rw [h0]
    exact stdGaussCdf_lt_one (-L)
  exact ⟨hlt1, hlt2⟩

end GyiresConjecture20
