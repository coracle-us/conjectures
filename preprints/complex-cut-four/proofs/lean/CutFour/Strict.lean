import CutFour.Universal
import CutFour.Sic.Derivative

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
namespace CutTorus


open CutNoise (minor shift)
open CutPauli (o)
open Filter Topology

def strictCheck (a b c d ω : ℝ) : Prop :=
  ((a+b-c-d)/2)^2 + ω^2 < (Real.sqrt (a*b) + Real.sqrt (c*d))^2

def Strict (C : Out) : Prop :=
  strictCheck (minor C 0) (minor C 1) (minor C 2) (minor C 3) (o C)

theorem scale_strictCheck {a b c d ω r : ℝ}
    (hr : 0 < r) (h : strictCheck a b c d ω) :
    strictCheck (r*a) (r*b) (r*c) (r*d) (r*ω) := by
  rw [strictCheck, show r*a*(r*b)=r^2*(a*b) by ring, show r*c*(r*d)=r^2*(c*d) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hs := mul_lt_mul_of_pos_left h (sq_pos_of_pos hr)
  apply lt_of_le_of_lt (le_of_eq (show _ = r^2*(((a+b-c-d)/2)^2 + ω^2) by ring))
  exact lt_of_lt_of_eq hs (by ring)

theorem strictCheck_of_angles {a b c d ω : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
      α*β*(((a+b-c-d)/2)^2 + ω^2) < (α*a+β*c)*(α*d+β*b)) :
    strictCheck a b c d ω := by
  let x := Real.sqrt (c*b)
  let y := Real.sqrt (a*d)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos hc hb)
  have hy : 0 < y := Real.sqrt_pos.mpr (mul_pos ha hd)
  let α := x/(x+y)
  let β := y/(x+y)
  have hxy : 0 < x+y := add_pos hx hy
  have hα : 0 < α := div_pos hx hxy
  have hβ : 0 < β := div_pos hy hxy
  have hsum : α + β = 1 := by rw [show α + β = (x+y)/(x+y) from (add_div _ _ _).symm,
    div_self hxy.ne']
  have h0 : α*y = β*x := by unfold α β; ring
  have h1 : x*y = Real.sqrt (a*b)*Real.sqrt (c*d) := by
    unfold x y
    rw [← Real.sqrt_mul (mul_pos hc hb).le,← Real.sqrt_mul (mul_pos ha hb).le]
    congr 1
    ring
  have he : (α*a+β*c)*(α*d+β*b) =
      α*β*(Real.sqrt (a*b)+Real.sqrt (c*d))^2 := by
    calc
      _ = α^2*y^2 + α*β*(a*b+c*d) + β^2*x^2 := by
        rw [show y^2 = a*d from Real.sq_sqrt (mul_pos ha hd).le,
            show x^2 = c*b from Real.sq_sqrt (mul_pos hc hb).le]
        ring
      _ = α*β*(a*b+2*(x*y)+c*d) := by
        linarith only [show (α*y-β*x)^2=0 by rw [h0,sub_self]; norm_num]
      _ = _ := by
        rw [h1, add_sq (Real.sqrt _),Real.sq_sqrt (mul_pos ha hb).le,
          Real.sq_sqrt (mul_pos hc hd).le]
        ring
  apply (mul_lt_mul_iff_right₀ (mul_pos hα hβ)).mp
  rw [← he]
  exact h α β hα hβ hsum


theorem strict_low {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) (he : ¬equi C) : Strict (mix vis C) := by
  have hm := minor_pos (shift_pd hp)
  have hs : Strict (shift C) := by
    apply strictCheck_of_angles (hm _) (hm _) (hm _) (hm _)
    intro α β ha hb ht
    obtain ⟨hn,hz⟩ := weighted_shift hp hd hr ha hb ht
    exact sub_pos.mp (hn.lt_of_ne (fun h => he (hz h.symm)))
  rw [mix_vis]
  simp only [Strict,minor_scale,o_scale]
  exact scale_strictCheck (pow_pos vis_pos 3) hs

def Extends (C : Out) : Prop := ∃ t : ℝ, vis < t ∧ mix t C ∈ cut

theorem strict_extends {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (ht : Strict (mix vis C)) : Extends C := by
  have hf : Continuous (fun t => mix t C) := by unfold mix; fun_prop
  have hc (i : Fin 4) : Continuous (fun t => minor (mix t C) i) := by
    unfold minor
    fun_prop
  have ho : Continuous (fun t => o (mix t C)) := by unfold o; fun_prop
  have hu : ∀ᶠ t : ℝ in 𝓝[>] vis, Strict (mix t C) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    unfold Strict strictCheck at *
    apply ContinuousAt.eventually_lt _ _ ht <;> fun_prop
  have hv : ∀ᶠ t : ℝ in 𝓝[>] vis, t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds vis_lt)
  have hw : ∀ᶠ t : ℝ in 𝓝[>] vis, vis < t := self_mem_nhdsWithin
  obtain ⟨t,ha,hb,hc'⟩ := (hw.and (hv.and hu)).exists
  exact ⟨t,ha,(scalar_iff (mix_pd hp (vis_pos.trans ha).le hb).posSemidef
    (mix_diag hd _)).mpr (le_of_lt hc')⟩

private theorem boundary_zero {a b c d ω : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : check a b c d ω) (hn : ¬strictCheck a b c d ω) :
    (4 * ω^2 - 2 * (a*b+a*c+a*d+b*c+b*d+c*d) + (a^2+b^2+c^2+d^2))^2 -
      64 * (a*b*c*d) = 0 := by
  have he := eq_of_le_of_not_lt h hn
  rw [add_sq (Real.sqrt _),Real.sq_sqrt (mul_nonneg ha hb),
      Real.sq_sqrt (mul_nonneg hc hd)] at he
  have hv : 4 * ω^2 - 2 * (a*b+a*c+a*d+b*c+b*d+c*d) + (a^2+b^2+c^2+d^2) =
      8 * Real.sqrt (a*b) * Real.sqrt (c*d) := by linarith only [he]
  rw [hv,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha hb), Real.sq_sqrt (mul_nonneg hc hd)]
  ring

theorem nonzero_extends {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hne : CutSic.F (mix vis C) ≠ 0) : Extends C := by
  apply strict_extends hp hd
  by_contra hn
  have hm := mix_pd hp vis_pos.le vis_lt
  have ht := (scalar_iff hm.posSemidef (mix_diag hd _)).mp (universal hp hd)
  have h := minor_nonneg hm.posSemidef
  exact hne (boundary_zero (h _) (h _) (h _) (h _) ht hn)

end CutTorus
