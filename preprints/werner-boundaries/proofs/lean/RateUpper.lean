import RateLower
import Mathlib.Tactic.Module

/-! # Absorbing the difference from a controlled approximation -/
noncomputable section
namespace WBBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : PointedCone ℝ X} {V : Submodule ℝ X}
  {B E A W : X} {a : ℕ} {μ r M c t ε F : ℝ}

def ray (B E : X) (μ t : ℝ) : X := (1+t*μ)⁻¹ • (B+t • E)

def Absorbs (P : PointedCone ℝ X) (B : X) (V : Submodule ℝ X) (r : ℝ) : Prop :=
  ∀ v ∈ V, ‖v‖ ≤ r → B+v ∈ P

/-- The mass estimate in a fixed norm and modulo the absorbable span. -/
def Approximation (P : PointedCone ℝ X) (V : Submodule ℝ X)
    (E A : X) (a : ℕ) (M : ℝ) : Prop :=
  ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 → ∃ u ∈ P, E + ε • A - u ∈ V ∧ ε^a * ‖u‖ ≤ M

theorem white_correction (h : W ∈ interior (P : Set X)) (A : X) :
    ∃ c : ℝ, 0 < c ∧ c • W - A ∈ P := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let c := (‖A‖+1)/δ
  have hc : 0 < c := by unfold c; positivity
  have hb : W - c⁻¹ • A ∈ P := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_lt_iff₀ hc]
    unfold c
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith
  have hs := PointedCone.smul_mem P hc.le hb
  rw [smul_sub,smul_inv_smul₀ hc.ne'] at hs
  exact ⟨c,hc,hs⟩

theorem restore (_hr : 0 < r) (hb : Absorbs P B V r) (ha : Approximation P V E A a M)
    (hw : c • W - A ∈ P) (ht : 0 ≤ t) (he : ε ∈ Set.Ioc 0 1)
    (hsize : t * (‖E‖+‖A‖+M) ≤ r * ε^a) :
    B+t • E + (t*ε*c) • W ∈ P := by
  obtain ⟨u,hu,hv,hM⟩ := ha ε he
  have hε : 0 < ε^a := pow_pos he.1 _
  have h1 : ε^a ≤ 1 := pow_le_one₀ he.1.le he.2
  have ha' : ‖E + ε • A‖ ≤ ‖E‖+‖A‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_of_le_one_left (norm_nonneg _) he.2
  have hbound : ε^a * ‖E + ε • A - u‖ ≤ ‖E‖+‖A‖+M := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε.le).trans ?_
    rw [mul_add]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h1).trans ha') hM
  have hs : ‖t • (E + ε • A - u)‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    apply le_of_mul_le_mul_right _ hε
    rw [mul_assoc, mul_comm _ (ε^a)]
    exact (mul_le_mul_of_nonneg_left hbound ht).trans hsize
  have hx := hb _ (V.smul_mem t hv) hs
  have hu' := PointedCone.smul_mem P ht hu
  have hw' := PointedCone.smul_mem P (mul_nonneg ht he.1.le) hw
  convert P.add_mem (P.add_mem hx hu') hw' using 1
  module

theorem normalize (h : B+t • E + (t*ε*c) • W ∈ P)
    (ht : 0 ≤ t) (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    ∃ z : ℝ, z ∈ Set.Icc 0 1 ∧ z ≤ t*ε*c ∧ mix (ray B E μ t) W z ∈ P := by
  let v := t*ε*c
  let q := 1+t*μ
  have hv : 0 ≤ v := by unfold v; positivity
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq' : 0 < q := by linarith
  have hd : 0 < q+v := by positivity
  have h1 : v/(q+v) ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left hq'.le)
  have h2 : v/(q+v) ≤ v := div_le_self hv (hq.trans (le_add_of_nonneg_right hv))
  refine ⟨v/(q+v),⟨div_nonneg hv hd.le,h1⟩,h2,?_⟩
  have he : (1-v/(q+v))*q⁻¹ = (q+v)⁻¹ := by field_simp; ring
  have h3 := PointedCone.smul_mem P (inv_nonneg.mpr hd.le) h
  change (1-v/(q+v)) • (q⁻¹ • (B+t • E)) + (v/(q+v)) • W ∈ P
  rw [smul_smul,he,div_eq_inv_mul,← smul_smul,← smul_add]
  exact h3

theorem noise_upper (hr : 0 < r) (hb : Absorbs P B V r) (ha : Approximation P V E A a M)
    (hw : c • W - A ∈ P) (hc : 0 < c) (ha0 : 0 < a) (hμ : 0 ≤ μ)
    (hF : 0 < F) (hsize : ‖E‖+‖A‖+M ≤ r*F)
    (ht : t ∈ Set.Ioc 0 (1/F)) :
    ∃ z : ℝ, z ∈ Set.Icc 0 1 ∧ mix (ray B E μ t) W z ∈ P ∧
      z^a ≤ c^a * F * t^(a+1) := by
  let e := (F*t) ^ (a:ℝ)⁻¹
  have hft := mul_pos hF ht.1
  have he : 0 < e := Real.rpow_pos_of_pos hft _
  have hep : e^a = F*t := Real.rpow_inv_natCast_pow hft.le ha0.ne'
  have he1 : e ≤ 1 := by
    apply (pow_le_pow_iff_left₀ he.le zero_le_one ha0.ne').mp
    rw [hep,one_pow,mul_comm]
    exact (le_div_iff₀ hF).mp ht.2
  have hv : t * (‖E‖+‖A‖+M) ≤ r * e^a := by
    rw [hep]
    exact (mul_le_mul_of_nonneg_left hsize ht.1.le).trans (le_of_eq (by ring))
  have h := restore hr hb ha hw ht.1.le ⟨he,he1⟩ hv
  obtain ⟨z,hz,hle,hmem⟩ := normalize h ht.1.le hμ he.le hc.le
  refine ⟨z,hz,hmem,(pow_le_pow_left₀ hz.1 hle _).trans ?_⟩
  rw [mul_pow,mul_pow,hep]
  exact le_of_eq (by ring)

end WBBoundary
