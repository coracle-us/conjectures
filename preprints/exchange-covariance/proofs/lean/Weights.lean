import Copies
import Mathlib.Analysis.SpecificLimits.Basic
/-!
# Arbitrary positive real element weights

Parallelize integral weights away from the marks, then use homogeneity and
pointwise approximation by positive rational weights with a common denominator.
-/
open Finset Filter Topology
noncomputable section
namespace Corr
variable {α : Type*} [DecidableEq α] [Fintype α]
variable (M : Matroid α) (e f : α)

def clip (e f : α) (m : α → ℕ) (x : α) := if x=e ∨ x=f then 1 else m x

lemma mark_out (hne : e ≠ f) (m : α → ℕ) (u v : Bool) :
    mass M (fun x => m x) e f u v = (if u then (m e:ℝ) else 1)*(if v then (m f:ℝ) else 1)*
      mass M (fun x => clip e f m x) e f u v := by
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro B hb
  obtain ⟨_,hu,hv⟩ := mem_slice.mp hb
  have h (i) : (m i:ℝ) =
      (if i=e then (m i:ℝ) else 1)*(if i=f then (m i:ℝ) else 1)*clip e f m i := by
    by_cases he : i=e
    · simp [he,hne,clip]
    by_cases hf : i=f
    · simp [hf,hne.symm,clip]
    simp [he,hf,clip]
  calc
    _ = ∏ i ∈ B, ((if i=e then (m i:ℝ) else 1)*(if i=f then (m i:ℝ) else 1)*clip e f m i) :=
      prod_congr rfl fun i _ => h i
    _ = _ := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',prod_ite_eq']
      simp only [hu,hv]

lemma scale_mass (w : α → ℝ) (x : ℝ) (u v : Bool) (A : Set α) (ha : M.IsBase A) :
    mass M (fun i => w i / x) e f u v = mass M w e f u v / x^A.ncard := by
  unfold mass
  rw [sum_div]
  apply sum_congr rfl
  intro B hb
  have he := (mem_slice.mp hb).1.ncard_eq_ncard_of_isBase ha
  rw [Set.ncard_coe_finset] at he
  rw [prod_div_distrib,prod_const,he]

lemma mass_one (u v : Bool) :
    mass M (fun _ => 1) e f u v = (cell M e f u v : ℝ) := by
  simp only [mass,prod_const_one,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma lift_bound (hne : e ≠ f) {k l : ℝ}
    (h : ∀ (m : α → ℕ), (∀ i, 0 < m i) → ∀ a b : Copies m, a ≠ b →
      k*(cell (M.comap Sigma.fst) a b true true:ℝ)*cell (M.comap Sigma.fst) a b false false ≤
      l*(cell (M.comap Sigma.fst) a b true false:ℝ)*cell (M.comap Sigma.fst) a b false true)
    (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    k*mass M w e f true true*mass M w e f false false ≤
    l*mass M w e f true false*mass M w e f false true := by
  have nat (m : α → ℕ) (hm : ∀ i, 0 < m i) :
      k*mass M (fun i => m i) e f true true*mass M (fun i => m i) e f false false ≤
      l*mass M (fun i => m i) e f true false*mass M (fun i => m i) e f false true := by
    let n := clip e f m
    have hp (i) : 0 < n i := by unfold n clip; split <;> simp [hm]
    let a : Copies n := ⟨e,0,hp e⟩
    let b : Copies n := ⟨f,0,hp f⟩
    have ha : n a.fst=1 := by simp [a,n,clip]
    have hb : n b.fst=1 := by simp [b,n,clip]
    have hh := h n hp a b (fun he => hne (congrArg Sigma.fst he))
    simp only [mass_count M hp a b ha hb,a,b,n] at hh
    simp only [mark_out M e f hne m,Bool.false_eq_true,if_false,if_true,one_mul,mul_one]
    have hpos : 0 ≤ (m e:ℝ)*m f := by positivity
    linarith only [mul_le_mul_of_nonneg_left hh hpos]
  let m (x : ℝ) (i : α) := ⌈w i*x⌉₊
  let a (x : ℝ) (i : α) := (m x i:ℝ)/x
  have lim (u v : Bool) : Tendsto (fun x => mass M (a x) e f u v) atTop
      (𝓝 (mass M w e f u v)) :=
    tendsto_finsetSum _ fun B _ =>
      tendsto_finsetProd B (fun i _ => tendsto_nat_ceil_mul_div_atTop (hw i).le)
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (lim true true)).mul (lim false false))
    ((tendsto_const_nhds.mul (lim true false)).mul (lim false true)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hmx (i) : 0 < m x i := Nat.ceil_pos.mpr (mul_pos (hw i) hx)
  obtain ⟨A,ha⟩ := M.exists_isBase
  have he (u v) := scale_mass M e f (fun i => m x i) x u v A ha
  change k*mass M (a x) e f true true*mass M (a x) e f false false ≤
    l*mass M (a x) e f true false*mass M (a x) e f false true
  unfold a
  rw [he,he,he,he]
  have h₁ := nat (m x) hmx
  have h₂ : 0 ≤ (x^A.ncard)⁻¹^2 := sq_nonneg _
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂]

theorem weighted_correlation (hne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    4 * mass M w e f true true * mass M w e f false false ≤
      (3+2*Real.sqrt 2) * mass M w e f true false * mass M w e f false true :=
  lift_bound M e f hne (fun _ _ a b h => correlation _ a b h) w hw

variable {V κ : Type*}

theorem weighted_code [Fintype κ] [Zero κ] [One κ] [NeZero (1:κ)]
    {v : α → V → κ} (hc : Code M v) (x₀ : V) (h₀ : ∀ i, v i x₀ = 0)
    (hne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    (factor (Fintype.card κ))^2 * mass M w e f true true * mass M w e f false false ≤
      mass M w e f true false * mass M w e f false true := by
  rw [← one_mul (mass M w e f true false)]
  apply lift_bound M e f hne _ w hw
  intro m hm a b hn
  rw [one_mul,mul_assoc]
  exact code_correlation _ (hc.comap (fst_surj hm)) x₀ (fun i => h₀ i.fst) a b hn

theorem weighted_field [Field κ] [Fintype κ] [AddCommGroup V] [Module κ V]
    {v : α → V →ₗ[κ] κ} (hv : Represents M v)
    (hne : e ≠ f) (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    (factor (Fintype.card κ))^2 * mass M w e f true true * mass M w e f false false ≤
      mass M w e f true false * mass M w e f false true :=
  weighted_code M e f hv.code 0 (fun i => map_zero (v i)) hne w hw

end Corr
#print axioms Corr.weighted_correlation
#print axioms Corr.weighted_field
