import CutFour.DisksDefs

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour CutDisks
namespace CutTorus


def link (C : Out) : ℂ := C 1 2 * C 2 3 * conj (C 1 3) -
  conj (C 0 1) * C 0 3 * conj (C 1 3) + conj (C 0 2) * conj (C 2 3) * C 0 3 -
    C 1 2 * C 0 1 * conj (C 0 2) - C 2 3 * conj (C 2 3) + C 0 1 * conj (C 0 1)

theorem sq_abs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 2600000 in
/-- The only nontrivial elimination identity. All six upper entries are free. -/
theorem link_sq (C : Out) : ‖link C‖ ^ 2 =
    ‖g C * h C - k C * l C‖ ^ 2 + (B C - D₀ C) *
      (A C * E C * (B C - D₀ C) - A C * (‖h C‖ ^ 2 - ‖l C‖ ^ 2) -
       E C * (‖g C‖ ^ 2 - ‖k C‖ ^ 2)) := by
  apply Complex.ofReal_injective
  simp only [link,g,h,k,l,A,E,B,D₀,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_one,sq_abs,map_sub,map_add,map_mul,Complex.conj_conj]
  ring

theorem weighted_norm (p q : ℂ) (r s : ℝ) :
    ‖(r : ℂ) * p - (s : ℂ) * q‖ ^ 2 =
      r*s*‖p-q‖ ^ 2 + (r^2-r*s)*‖p‖ ^ 2 + (s^2-r*s)*‖q‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,sq_abs,map_sub,map_mul,Complex.conj_ofReal]
  rw [Complex.ofReal_pow r, Complex.ofReal_pow s]
  ring

theorem eliminate (C : Out) :
    ‖(D₀ C : ℂ) * (g C * h C) - (B C : ℂ) * (k C * l C)‖ ^ 2 -
      D₀ C ^ 2 * d₁ C * d₂ C - B C ^ 2 * d₃ C * d₄ C =
    B C * D₀ C * (‖link C‖ ^ 2 - d₁ C * d₂ C - d₃ C * d₄ C) := by
  rw [weighted_norm,link_sq,norm_mul (g C),norm_mul (k C)]
  unfold d₁ d₂ d₃ d₄
  ring

theorem quad (C : Out) :
    (link C).re = (d₁ C + d₂ C - d₃ C - d₄ C) / 2 := by
  simp only [link,d₁,d₂,d₃,d₄,g,h,k,l,A,E,B,D₀,Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_im]
  ring

end CutTorus
