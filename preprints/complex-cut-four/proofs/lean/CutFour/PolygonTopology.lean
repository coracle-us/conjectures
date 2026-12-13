import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Compact projections, circles and annuli -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

/-- A separation descends to a separation of the image if every fiber is preconnected. -/
theorem compact_projection {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {s : Set E} {f : E → F} (hc : IsCompact s) (hf : Continuous f)
    (hi : IsPreconnected (f '' s)) (h : ∀ t, IsPreconnected {x | x ∈ s ∧ f x = t}) :
    IsPreconnected s := by
  rw [isPreconnected_closed_iff] at hi ⊢
  intro U V hU hV hcov hu hv
  let A := f '' (s ∩ U)
  let B := f '' (s ∩ V)
  have hA : IsClosed A := ((hc.inter_right hU).image hf).isClosed
  have hB : IsClosed B := ((hc.inter_right hV).image hf).isClosed
  have hAB : f '' s ⊆ A ∪ B := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hcov hx with hxu | hxv
    · exact Or.inl ⟨x,⟨hx,hxu⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hxv⟩,rfl⟩
  obtain ⟨x,hxs,hxu⟩ := hu
  obtain ⟨y,hys,hyv⟩ := hv
  obtain ⟨t,_,⟨a,⟨ha,hau⟩,hat⟩,⟨b,⟨hb,hbv⟩,hbt⟩⟩ :=
    hi A B hA hB hAB ⟨f x,⟨x,hxs,rfl⟩,⟨x,⟨hxs,hxu⟩,rfl⟩⟩
      ⟨f y,⟨y,hys,rfl⟩,⟨y,⟨hys,hyv⟩,rfl⟩⟩
  obtain ⟨z,⟨hz,_⟩,hzu,hzv⟩ := isPreconnected_closed_iff.mp (h t) U V hU hV
    (fun _ hp ↦ hcov hp.1) ⟨a,⟨ha,hat⟩,hau⟩ ⟨b,⟨hb,hbt⟩,hbv⟩
  exact ⟨z,hz,hzu,hzv⟩

def unit : Set ℂ := {z | ‖z‖ = 1}

theorem unit_compact : IsCompact unit := by
  simpa [unit, Metric.sphere] using isCompact_sphere (0 : ℂ) 1

theorem unit_preconnected : IsPreconnected unit := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  simpa [unit, Metric.sphere] using isPreconnected_sphere hr (0 : ℂ) 1

/-- Equal moduli are exactly the orbits of the circle action, including zero. -/
theorem turn {x y : ℂ} (h : ‖x‖ = ‖y‖) : ∃ u : ℂ, ‖u‖ = 1 ∧ x * u = y := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, eq_comm, norm_eq_zero] at h
    exact ⟨1, norm_one, by rw [hx,h,mul_one]⟩
  · refine ⟨y / x, ?_, ?_⟩
    · rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hx)]
    · exact mul_div_cancel₀ y hx

theorem annulus_preconnected {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  let f (p : ℝ × ℂ) := (p.1 : ℂ) * p.2
  have he : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} = f '' (Set.Icc a b ×ˢ unit) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,heu⟩ := turn (x := (‖z‖ : ℂ)) (y := z) (by simp)
      exact ⟨(‖z‖,u), ⟨hz,hu⟩, heu⟩
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      change ‖u‖ = 1 at hu
      change r ∈ Set.Icc a b at hr
      have he : ‖f (r,u)‖ = r := by
        simp [f, hu, Real.norm_eq_abs, abs_of_nonneg (ha.trans hr.1)]
      exact show a ≤ ‖f (r,u)‖ ∧ ‖f (r,u)‖ ≤ b from by rw [he]; exact hr
  rw [he]
  exact (isPreconnected_Icc.prod unit_preconnected).image f (by unfold f; fun_prop)

end
end CutPolygon
