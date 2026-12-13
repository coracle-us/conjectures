import Hypertree.Core
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! Labelled projective configurations over ℂ and their cross-ratios. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


variable {I : Type}

/-- The determinant on two columns. -/
def wedge (v w : ℂ × ℂ) : ℂ := v.1 * w.2 - v.2 * w.1

structure Configuration (I : Type) where
  col : I → ℂ × ℂ
  nonzero : ∀ i, col i ≠ 0
  separate : ∀ i j, i ≠ j → wedge (col i) (col j) ≠ 0

def Configuration.rational (V : Configuration I) : Prop :=
  ∀ i, ∃ x y : ℚ, V.col i = ((x : ℂ), (y : ℂ))

def br (V : Configuration I) (i j : I) : ℂ := wedge (V.col i) (V.col j)

theorem br_ne (V : Configuration I) {i j : I} (h : i ≠ j) : br V i j ≠ 0 :=
  V.separate i j h

theorem br_swap (V : Configuration I) (i j : I) : br V i j = -br V j i := by
  unfold br wedge
  ring

@[simp] theorem br_self (V : Configuration I) (i : I) : br V i i = 0 := by
  unfold br wedge
  ring

def cross (V : Configuration I) (i j k l : I) : ℂ :=
  br V i j * br V k l / (br V i k * br V j l)

/-- A single invertible 2 by 2 matrix acts on the columns, with individual
nonzero column scalings. -/
def Equivalent (V W : Configuration I) : Prop :=
  ∃ (a b c d : ℂ) (s : I → ℂ), a * d - b * c ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
    ∀ i, W.col i = (s i * (a * (V.col i).1 + b * (V.col i).2),
                    s i * (c * (V.col i).1 + d * (V.col i).2))

variable {U V W : Configuration I}

theorem Equivalent.refl (V : Configuration I) : Equivalent V V := by
  refine ⟨1, 0, 0, 1, fun _ ↦ 1, by simp, by simp, ?_⟩
  intro i
  simp

theorem Equivalent.symm (h : Equivalent V W) : Equivalent W V := by
  obtain ⟨a, b, c, d, s, hdet, hs, h⟩ := h
  refine ⟨d, -b, -c, a, fun i ↦ (s i * (a*d-b*c))⁻¹, ?_, ?_, ?_⟩
  · rw [show d * a - -b * -c = a * d - b * c by ring]
    exact hdet
  · exact fun i ↦ inv_ne_zero (mul_ne_zero (hs i) hdet)
  · intro i
    have hzero := mul_ne_zero (hs i) hdet
    rw [h i]
    apply Prod.ext
    · dsimp only
      rw [eq_inv_mul_iff_mul_eq₀ hzero]
      ring
    · dsimp only
      rw [eq_inv_mul_iff_mul_eq₀ hzero]
      ring

theorem Equivalent.trans (h₁ : Equivalent U V) (h₂ : Equivalent V W) :
    Equivalent U W := by
  obtain ⟨a, b, c, d, s, hdet, hs, h⟩ := h₁
  obtain ⟨A, B, C, D, t, hdet', ht, h'⟩ := h₂
  refine ⟨A*a+B*c, A*b+B*d, C*a+D*c, C*b+D*d, fun i ↦ t i * s i,
    ?_, fun i ↦ mul_ne_zero (ht i) (hs i), ?_⟩
  · rw [show (A*a+B*c)*(C*b+D*d)-(A*b+B*d)*(C*a+D*c) =
          (A*D-B*C)*(a*d-b*c) by ring]
    exact mul_ne_zero hdet' hdet
  · intro i
    rw [h' i, h i]
    apply Prod.ext <;> dsimp only <;> ring

def projective (I : Type) : Setoid (Configuration I) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

abbrev Moduli (I : Type) := Quotient (projective I)

def point (V : Configuration I) : Moduli I := Quotient.mk _ V

theorem point_eq_iff : point V = point W ↔ Equivalent V W :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

theorem Equivalent.brackets (h : Equivalent V W) :
    ∃ (δ : ℂ) (s : I → ℂ), δ ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
    ∀ i j, br W i j = δ * (s i * s j) * br V i j := by
  obtain ⟨a, b, c, d, s, hdet, hs, h⟩ := h
  refine ⟨a*d-b*c, s, hdet, hs, ?_⟩
  intro i j
  simp only [br, wedge, h]
  ring

theorem Equivalent.cross_eq (h : Equivalent V W) (i j k l : I) :
    cross W i j k l = cross V i j k l := by
  obtain ⟨δ, s, hδ, hs, hb⟩ := h.brackets
  let r := δ * δ * (s i * s j) * (s k * s l)
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hδ)
    (mul_ne_zero (hs i) (hs j))) (mul_ne_zero (hs k) (hs l))
  unfold cross
  rw [show br W i j * br W k l = r * (br V i j * br V k l) by rw [hb, hb]; unfold r; ring,
      show br W i k * br W j l = r * (br V i k * br V j l) by rw [hb, hb]; unfold r; ring]
  exact mul_div_mul_left _ _ hr

theorem point_ne_of_cross {i j k l : I}
    (h : cross V i j k l ≠ cross W i j k l) : point V ≠ point W :=
  fun e ↦ h ((point_eq_iff.mp e).cross_eq i j k l).symm

end Hypertree
