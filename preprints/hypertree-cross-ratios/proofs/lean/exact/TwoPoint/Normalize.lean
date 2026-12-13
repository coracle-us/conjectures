import TwoPoint.Gauge

/-! Every point of the monomial fiber admits a representative with fixed edge determinants. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace TwoPoint
open Hypertree
open Module Finset
open Matrix


variable {I : Type} (W : Configuration I) {δ : ℂ} {s : I → ℂ}

def scale (δ : ℂ) (s : I → ℂ) (i : I) : ℂ × ℂ :=
  ((s i)⁻¹ * (δ⁻¹ * (W.col i).1), (s i)⁻¹ * (W.col i).2)

theorem scale_wedge (δ : ℂ) (s : I → ℂ) (i j : I) :
    wedge (scale W δ s i) (scale W δ s j) = (δ * (s i * s j))⁻¹ * br W i j := by
  simp only [scale, br, wedge, mul_inv]
  ring

def normalize (hδ : δ ≠ 0) (hs : ∀ i, s i ≠ 0) : Configuration I where
  col := scale W δ s
  nonzero i := by
    intro e
    apply W.nonzero i
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp [scale, hδ, hs] at e1 e2
    exact Prod.ext e1 e2
  separate i j h := by
    rw [scale_wedge]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero hδ (mul_ne_zero (hs i) (hs j)))) (br_ne W h)

theorem point_normalize (hδ : δ ≠ 0) (hs : ∀ i, s i ≠ 0) :
    point (normalize W hδ hs) = point W := by
  symm
  apply point_eq_iff.mpr
  refine ⟨δ⁻¹, 0, 0, 1, fun i ↦ (s i)⁻¹, by simp [hδ], fun i ↦ inv_ne_zero (hs i), ?_⟩
  intro i
  simp [normalize, scale]

variable {T : Type} [LinearOrder I] [Fintype I] {f : T → Triple I}

theorem Gauge.representative {o : I} (g : Gauge f o) (V : Configuration I) (z : Moduli I) :
    phi f z = phi f (point V) ↔ ∃ W : Configuration I, point W = z ∧ SameEdges f V W := by
  constructor
  · refine Quotient.inductionOn z ?_
    intro U h
    obtain ⟨δ, s, hδ, hs, he⟩ := g.scalings (V := V) (W := U) h.symm
    refine ⟨normalize U hδ hs, point_normalize U hδ hs, ?_⟩
    intro e
    change br V e.left e.right = wedge (scale U δ s e.left) (scale U δ s e.right)
    rw [scale_wedge, he e, inv_mul_cancel_left₀ (mul_ne_zero hδ (mul_ne_zero (hs _) (hs _)))]
  · rintro ⟨U, rfl, hu⟩
    exact hu.image.symm

end TwoPoint
