import CutFour.PolygonTriangle

/-! # Signed triangle fibers

For a nonzero resultant the orientation fixes both edge vectors. A vanishing
coefficient leaves its phase unconstrained. At zero resultant the solution is
a circle orbit, or two free circles when both coefficients vanish.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped ComplexConjugate
noncomputable section

theorem side_zero (s : Bool) : side s 0 := by cases s <;> simp [side]

theorem oriented_zero (p x : Pair) (s : Bool) (h : total p x = 0) : oriented p s x := by
  rw [oriented,h,map_zero,mul_zero]
  exact side_zero s

private theorem signed_unique {s : Bool} {x y : ℂ}
    (hx : side s x) (hy : side s y) (hr : x.re = y.re)
    (hn : Complex.normSq x = Complex.normSq y) : x = y := by
  rw [Complex.normSq_apply, Complex.normSq_apply, hr] at hn
  have hs : x.im ^ 2 = y.im ^ 2 := by nlinarith
  apply Complex.ext hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · cases s <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at hx hy <;> linarith

private theorem first_sq {p x : Pair} (hx : x ∈ circles) :
    Complex.normSq (p.1 * x.1) = ‖p.1‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_mul, show ‖x.1‖ = 1 from hx.1, mul_one]

private theorem second_sq {p x : Pair} {s : Bool} {t : ℂ} (hx : x ∈ triangle p s t) :
    Complex.normSq (p.1 * x.1 - t) = ‖p.2‖ ^ 2 := by
  rw [← hx.2.1, total, sub_add_cancel_left, Complex.normSq_eq_norm_sq, norm_neg, norm_mul,
    show ‖x.2‖ = 1 from hx.1.2, mul_one]

theorem vectors_unique {p x y : Pair} {s : Bool} {t : ℂ} (ht : t ≠ 0)
    (hx : x ∈ triangle p s t) (hy : y ∈ triangle p s t) :
    p.1 * x.1 = p.1 * y.1 ∧ p.2 * x.2 = p.2 * y.2 := by
  have hr : (p.1 * x.1 * conj t).re = (p.1 * y.1 * conj t).re := by
    have h := (second_sq hx).trans (second_sq hy).symm
    rw [Complex.normSq_sub, Complex.normSq_sub, first_sq hx.1, first_sq hy.1] at h
    linarith
  have hn : Complex.normSq (p.1 * x.1 * conj t) = Complex.normSq (p.1 * y.1 * conj t) := by
    rw [map_mul, map_mul (Complex.normSq) (p.1 * y.1), first_sq hx.1, first_sq hy.1]
  have hsx := hx.2.2
  have hsy := hy.2.2
  rw [oriented,hx.2.1] at hsx
  rw [oriented,hy.2.1] at hsy
  have h₁ := mul_right_cancel₀ (show conj t ≠ 0 by simpa using ht) (signed_unique hsx hsy hr hn)
  have h := hx.2.1.trans hy.2.1.symm
  rw [total,total,h₁] at h
  exact ⟨h₁,add_left_cancel h⟩

theorem phases_unique {p x y : Pair} {s : Bool} {t : ℂ} (ht : t ≠ 0)
    (hp : p.1 ≠ 0) (hq : p.2 ≠ 0)
    (hx : x ∈ triangle p s t) (hy : y ∈ triangle p s t) : x = y := by
  obtain ⟨h₁,h₂⟩ := vectors_unique ht hx hy
  exact Prod.ext (mul_left_cancel₀ hp h₁) (mul_left_cancel₀ hq h₂)

private theorem cut_preconnected (a z : ℂ) :
    IsPreconnected {u : ℂ | ‖u‖ = 1 ∧ a * u = a * z} := by
  by_cases ha : a = 0
  · simpa [ha, unit] using unit_preconnected
  apply Set.Subsingleton.isPreconnected
  intro x hx y hy
  exact mul_left_cancel₀ ha (hx.2.trans hy.2.symm)

private theorem nonzero_triangle {p x : Pair} {s : Bool} {t : ℂ} (ht : t ≠ 0)
    (hx : x ∈ triangle p s t) : IsPreconnected (triangle p s t) := by
  have he : triangle p s t =
      {u : ℂ | ‖u‖ = 1 ∧ p.1 * u = p.1 * x.1} ×ˢ {u : ℂ | ‖u‖ = 1 ∧ p.2 * u = p.2 * x.2} := by
    ext y
    constructor
    · intro hy
      obtain ⟨e₁,e₂⟩ := vectors_unique ht hy hx
      exact ⟨⟨hy.1.1,e₁⟩,⟨hy.1.2,e₂⟩⟩
    · rintro ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩⟩
      have e : total p y = total p x := by rw [total,total,e₁,e₂]
      exact ⟨⟨h₁,h₂⟩, e.trans hx.2.1, by rw [oriented,e,e₁]; exact hx.2.2⟩
  rw [he]
  exact (cut_preconnected _ _).prod (cut_preconnected _ _)

private theorem zero_triangle {p x : Pair} {s : Bool} (hx : x ∈ triangle p s 0) :
    IsPreconnected (triangle p s 0) := by
  obtain ⟨h₁,h₂⟩ : ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 := hx.1
  by_cases hp : p.1 = 0
  · have hq : p.2 = 0 := by
      have h := hx.2.1
      rw [total,hp,zero_mul,zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right (by intro he; simp [he] at h₂)
    have he : triangle p s 0 = circles := by
      ext z
      constructor
      · exact fun hz ↦ hz.1
      · intro hz
        have e : total p z = 0 := by simp [total,hp,hq]
        exact ⟨hz,e,oriented_zero _ _ _ e⟩
    rw [he]
    exact circles_preconnected
  let f (u : ℂ) : Pair := (x.1 * u, x.2 * u)
  have hm (u) : total p (f u) = 0 := by
    calc
      _ = total p x * u := by simp only [f,total,add_mul,mul_assoc]
      _ = _ := by rw [hx.2.1,zero_mul]
  have he : triangle p s 0 = f '' unit := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,eu⟩ := turn (x := x.2) (y := y.2) (h₂.trans (show ‖y.2‖ = 1 from hy.1.2).symm)
      refine ⟨u,hu,Prod.ext ?_ eu⟩
      have h := (hm u).trans hy.2.1.symm
      rw [total,total,show (f u).2 = y.2 from eu] at h
      exact mul_left_cancel₀ hp (add_right_cancel h)
    · rintro ⟨u,hu,rfl⟩
      change ‖u‖ = 1 at hu
      exact ⟨⟨show ‖x.1 * u‖ = 1 by simp [h₁,hu],show ‖x.2 * u‖ = 1 by simp [h₂,hu]⟩,
        hm u, oriented_zero _ _ _ (hm u)⟩
  rw [he]
  exact unit_preconnected.image _ (by unfold f; fun_prop)

theorem triangle_preconnected (p : Pair) (s : Bool) (t : ℂ) :
    IsPreconnected (triangle p s t) := by
  rcases (triangle p s t).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h]
    exact isPreconnected_empty
  by_cases ht : t = 0
  · subst t
    exact zero_triangle hx
  exact nonzero_triangle ht hx

end
end CutPolygon
