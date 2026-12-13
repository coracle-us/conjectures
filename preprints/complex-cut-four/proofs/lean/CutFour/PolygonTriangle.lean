import CutFour.PolygonTopology

/-! # Resultants of two edges, with either choice of orientation -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped ComplexConjugate
noncomputable section

abbrev Pair := ℂ × ℂ

def circles : Set Pair := unit ×ˢ unit

theorem circles_preconnected : IsPreconnected circles :=
  unit_preconnected.prod unit_preconnected

theorem circles_compact : IsCompact circles := unit_compact.prod unit_compact

def total (p x : Pair) := p.1 * x.1 + p.2 * x.2

def low (p : Pair) := |‖p.2‖ - ‖p.1‖|

def high (p : Pair) := ‖p.1‖ + ‖p.2‖

def side (s : Bool) (z : ℂ) : Prop := if s then 0 ≤ z.im else z.im ≤ 0

def oriented (p : Pair) (s : Bool) (x : Pair) : Prop :=
  side s (p.1 * x.1 * conj (total p x))

def triangle (p : Pair) (s : Bool) (t : ℂ) : Set Pair :=
  {x | x ∈ circles ∧ total p x = t ∧ oriented p s x}

theorem side_exists (z : ℂ) : ∃ s, side s z := by
  rcases le_total 0 z.im with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem side_either (s : Bool) (z : ℂ) : side s z ∨ side s (conj z) := by
  cases s <;> simp [side] <;> exact le_total _ _

theorem side_closed {E : Type} [TopologicalSpace E] {f : E → ℂ}
    (s : Bool) (hf : Continuous f) : IsClosed {x | side s (f x)} := by
  cases s
  · exact isClosed_le (Complex.continuous_im.comp hf) continuous_const
  · exact isClosed_le continuous_const (Complex.continuous_im.comp hf)

theorem bounds (p : Pair) {x : Pair} (hx : x ∈ circles) :
    low p ≤ ‖total p x‖ ∧ ‖total p x‖ ≤ high p := by
  obtain ⟨h₁,h₂⟩ : ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 := hx
  constructor
  · have h := abs_norm_sub_norm_le (p.2 * x.2) (-(p.1 * x.1))
    rwa [norm_neg, norm_mul, norm_mul, h₁, h₂, mul_one, mul_one, sub_neg_eq_add, add_comm] at h
  · simpa [high, total, h₁, h₂] using norm_add_le (p.1 * x.1) (p.2 * x.2)

theorem realize (p : Pair) (a b : ℂ) (ha : ‖a‖ = ‖p.1‖) (hb : ‖b‖ = ‖p.2‖) :
    ∃ x ∈ circles, p.1 * x.1 = a ∧ p.2 * x.2 = b := by
  obtain ⟨u,hu,eu⟩ := turn ha.symm
  obtain ⟨v,hv,ev⟩ := turn hb.symm
  exact ⟨(u,v),⟨hu,hv⟩,eu,ev⟩

theorem opposite (p : Pair) :
    ∃ x ∈ circles, p.1 * x.1 = -(‖p.1‖ : ℂ) ∧ p.2 * x.2 = (‖p.2‖ : ℂ) :=
  realize _ _ _ (by simp) (by simp)

theorem parallel (p : Pair) :
    ∃ x ∈ circles, p.1 * x.1 = (‖p.1‖ : ℂ) ∧ p.2 * x.2 = (‖p.2‖ : ℂ) :=
  realize _ _ _ (by simp) (by simp)

theorem triangle_exists (p : Pair) (t : ℂ) (hl : low p ≤ ‖t‖) (hu : ‖t‖ ≤ high p) :
    ∃ x ∈ circles, total p x = t := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := opposite p
  obtain ⟨y,hy,hy₁,hy₂⟩ := parallel p
  have el : ‖total p x‖ = low p := by
    rw [total, hx₁, hx₂, add_comm, ← sub_eq_add_neg, ← Complex.ofReal_sub]
    rw [Complex.norm_real, Real.norm_eq_abs, low]
  have eu : ‖total p y‖ = high p := by
    rw [total, hy₁, hy₂, ← Complex.ofReal_add]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), high]
  have hc : Continuous (fun z ↦ ‖total p z‖) := by unfold total; fun_prop
  obtain ⟨z,hz,he⟩ := circles_preconnected.intermediate_value hx hy hc.continuousOn
    (show ‖t‖ ∈ Set.Icc ‖total p x‖ ‖total p y‖ from ⟨el.trans_le hl, hu.trans_eq eu.symm⟩)
  obtain ⟨u,hu,heu⟩ := turn he
  obtain ⟨h₁,h₂⟩ : ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := hz
  exact ⟨(z.1 * u, z.2 * u), ⟨show ‖z.1 * u‖ = 1 by simp [hu,h₁],
    show ‖z.2 * u‖ = 1 by simp [hu,h₂]⟩,
    by simpa [total, add_mul, mul_assoc] using heu⟩

theorem oriented_exists (p : Pair) (s : Bool) (t : ℂ)
    (hl : low p ≤ ‖t‖) (hu : ‖t‖ ≤ high p) : (triangle p s t).Nonempty := by
  obtain ⟨x,hx,hxt⟩ := triangle_exists p t hl hu
  rcases side_either s (p.1 * x.1 * conj t) with hs | hs
  · exact ⟨x,hx,hxt,by rwa [oriented,hxt]⟩
  obtain ⟨h₁,h₂⟩ : ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 := hx
  obtain ⟨u,hu,he⟩ := turn (x := conj t) (y := t) (by simp)
  obtain ⟨y,hy,e₁,e₂⟩ := realize p (conj (p.1 * x.1) * u) (conj (p.2 * x.2) * u)
    (by simp [hu,h₁]) (by simp [hu,h₂])
  have hyt : total p y = t := by
    rw [total,e₁,e₂,← add_mul,← map_add,← total,hxt,he]
  refine ⟨y,hy,hyt,?_⟩
  rw [oriented,hyt,e₁,mul_assoc,mul_comm u,he]
  simpa only [map_mul, starRingEnd_self_apply] using hs

end
end CutPolygon
