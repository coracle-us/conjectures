import CutFour.PolygonFibers

/-! # Exact classification of disconnected four-edge phase fibers

In the strict regime both orientations of the longer pair occur, and the
orientation cannot vanish. This also gives the regularity in geometric form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutPolygon
open scoped Matrix ComplexConjugate
noncomputable section

private theorem interior_area {a b : ℂ} (hl : |‖b‖ - ‖a‖| < ‖a + b‖)
    (hu : ‖a + b‖ < ‖a‖ + ‖b‖) : (a * conj (a + b)).im ≠ 0 := by
  intro hz
  have hsq : (a * conj b).re ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [map_add,mul_add,Complex.mul_conj,Complex.add_im,Complex.ofReal_im,zero_add] at hz
    have h := Complex.normSq_eq_norm_sq (a * conj b)
    rw [Complex.normSq_apply,hz,zero_mul,add_zero,norm_mul,Complex.norm_conj,← sq] at h
    exact h
  have hs := Complex.normSq_add a b
  simp only [Complex.normSq_eq_norm_sq] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have hh := (sq_lt_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hu
    rw [h] at hs
    nlinarith
  · have hh := (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hl
    rw [sq_abs] at hh
    rw [h] at hs
    nlinarith

def area (e : Perm) (p x : Vec) : ℝ :=
  let q := right e p
  let v := (split e x).2
  (q.1 * v.1 * conj (total q v)).im

private theorem area_ne (e : Perm) (p : Vec)
    (hlo : low (right e p) < low (left e p)) (hhi : high (left e p) < high (right e p))
    {x : Vec} (hx : x ∈ fiber p) : area e p x ≠ 0 := by
  have he := (split_closed e _ _).mpr hx
  have hb := bounds (left e p) he.1.1
  rw [he.2] at hb
  have h₁ := hlo.trans_le hb.1
  have h₂ := hb.2.trans_lt hhi
  obtain ⟨h₃,h₄⟩ : ‖(split e x).2.1‖ = 1 ∧ ‖(split e x).2.2‖ = 1 := he.1.2
  apply interior_area
  · rw [norm_mul,norm_mul,h₃,h₄,mul_one,mul_one]
    exact h₁
  · rw [norm_mul,norm_mul,h₃,h₄,mul_one,mul_one]
    exact h₂

private theorem strict_disconnected (e : Perm) (p : Vec)
    (hlo : low (right e p) < low (left e p)) (hhi : high (left e p) < high (right e p)) :
    ¬ IsPreconnected (fiber p) := by
  have hc : Continuous (area e p) := by
    unfold area total split
    fun_prop
  have hu : ((1,1) : Pair) ∈ circles := ⟨norm_one,norm_one⟩
  obtain ⟨x,hx,_,hs⟩ := choice_exists e hu false p hlo.le hhi.le
  obtain ⟨y,hy,_,ht⟩ := choice_exists e hu true p hlo.le hhi.le
  intro h
  have hm := h.intermediate_value hx hy hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (area e p x) (area e p y) from ⟨hs,ht⟩)
  obtain ⟨z,hz,he⟩ := hm
  exact area_ne e p hlo hhi hz he

theorem disconnected_iff (p : Vec) :
    ¬ IsPreconnected (fiber p) ↔ ‖p (order p 0)‖ + ‖p (order p 3)‖ <
      ‖p (order p 1)‖ + ‖p (order p 2)‖ := by
  constructor
  · intro h
    have he := strict_low p h
    rw [right_low,left_low] at he
    linarith
  · intro h
    apply strict_disconnected (order p)
    · rw [right_low,left_low]
      linarith
    · simp only [high,left,right,norm_neg,Complex.norm_conj]
      linarith [sorted p (show (2 : Fin 4) ≤ 3 from by decide),
        sorted p (show (1 : Fin 4) ≤ 2 from by decide)]

theorem area_nonzero {p x : Vec} (hd : ¬ IsPreconnected (fiber p)) (hx : x ∈ fiber p) :
    area (order p) p x ≠ 0 :=
  area_ne _ _ (strict_low _ hd) (strict_high _ hd) hx

end
end CutPolygon
