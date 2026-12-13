import CutFour.Sic.TriangleDerivative
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Directional derivative of the boundary polynomial -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
namespace CutSic.Tangent

private theorem combine {a b c d o : ℝ → ℝ} {da db dc dd do' : ℝ}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (hc : HasDerivAt c dc 0) (hd : HasDerivAt d dd 0) (ho : HasDerivAt o do' 0)
    (a0 : a 0 = 1/4) (b0 : b 0 = 1/4) (c0 : c 0 = 1/4) (d0 : d 0 = 1/4)
    (o0 : (o 0)^2 = 1/4) :
    HasDerivAt (fun t =>
      (4 * (o t)^2 -
        2 * (a t*b t + a t*c t + a t*d t + b t*c t + b t*d t + c t*d t) +
        ((a t)^2 + (b t)^2 + (c t)^2 + (d t)^2))^2 - 64 * (a t*b t*c t*d t))
      (8 * o 0 * do' - 2 * (da + db + dc + dd)) 0 := by
  have hp := (((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (hb.mul hc)).add
    (hb.mul hd)).add (hc.mul hd)
  have hq := (((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)).add (hd.pow 2)
  have hinner := (((ho.pow 2).const_mul 4).sub (hp.const_mul 2)).add hq
  have hprod := (((ha.mul hb).mul hc).mul hd).const_mul 64
  convert (hinner.pow 2).sub hprod using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    a0, b0, c0, d0, o0]
  norm_num
  ring

private def rate (x : ℂ) (g : ℝ) : ℝ := -x.re / 2 - 2 * g * x.im

/-- All first-order imaginary cross terms cancel, leaving three times the
sum of the six real relative edge derivatives. -/
theorem derivative {C Y : Four} (hc : C.IsHermitian) (hd : ∀ i, C i i = 1)
    (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3) (hy : Y.IsHermitian)
    (hyd : ∀ i, Y i i = 1) {g : ℝ} (h : Origin (path C Y 0) g) :
    HasDerivAt (fun t => F (path C Y t)) (3 * edgeSum (ratio C Y)) 0 := by
  let R := ratio C Y
  let u := loopSum R 0 1 2
  let v := loopSum R 1 2 3
  let w := loopSum R 0 2 3
  let z := loopSum R 0 1 3
  have hR : R.IsHermitian := ratio_herm hc hy
  obtain ⟨hre, him⟩ := loop_identities hR
  change u.re + v.re + w.re + z.re = 2 * edgeSum R at hre
  change u.im - v.im + w.im - z.im = 0 at him
  obtain ⟨hu, h3⟩ := triangle_deriv he h.off (by decide) (by decide) (by decide) h.abc
  obtain ⟨hv, h0⟩ := triangle_deriv he h.off (by decide) (by decide) (by decide) h.bcd
  obtain ⟨hw, h1⟩ := triangle_deriv he h.off (by decide) (by decide) (by decide) h.acd
  obtain ⟨hz, h2⟩ := triangle_deriv he h.off (by decide) (by decide) (by decide) h.abd
  have ho : HasDerivAt (fun t => CutPauli.o (path C Y t)) (2 * g * edgeSum R) 0 := by
    have ht := ((hu.sub hv).add hw).sub hz
    have ht' : g * u.re - (-g) * v.re + g * w.re - (-g) * z.re = 2 * g * edgeSum R := by
      linear_combination g * hre
    rw [← ht']
    convert ht using 1 <;> try rfl
    funext t
    exact orientation (path_herm hc hy t)
  have hminor (i : Fin 4) :
      (fun t => CutNoise.minor (path C Y t) i) =
      fun t => face (path C Y t) (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) :=
    funext fun t => minor_face (path_herm hc hy t) (path_diag hd hyd t) i
  have ha : HasDerivAt (fun t => CutNoise.minor (path C Y t) 0) (rate v (-g)) 0 := by
    rw [hminor]; exact h0
  have hb : HasDerivAt (fun t => CutNoise.minor (path C Y t) 1) (rate w g) 0 := by
    rw [hminor]; exact h1
  have hcc : HasDerivAt (fun t => CutNoise.minor (path C Y t) 2) (rate z (-g)) 0 := by
    rw [hminor]; exact h2
  have hdd : HasDerivAt (fun t => CutNoise.minor (path C Y t) 3) (rate u g) 0 := by
    rw [hminor]; exact h3
  have hsum : rate v (-g) + rate w g + rate z (-g) + rate u g = -edgeSum R := by
    unfold rate
    linear_combination -hre / 2 - 2 * g * him
  have hs : (CutPauli.o (path C Y 0)) ^ 2 = 1/4 := by
    rw [h.orient, mul_pow, h.sq]
    norm_num
  have result := combine ha hb hcc hdd ho (h.minors 0) (h.minors 1) (h.minors 2)
    (h.minors 3) hs
  have hcoef :
      8 * CutPauli.o (path C Y 0) * (2 * g * edgeSum R) -
        2 * (rate v (-g) + rate w g + rate z (-g) + rate u g) = 3 * edgeSum R := by
    rw [h.orient, hsum]
    linear_combination 64 * edgeSum R * h.sq
  rw [hcoef] at result
  exact result

end CutSic.Tangent
