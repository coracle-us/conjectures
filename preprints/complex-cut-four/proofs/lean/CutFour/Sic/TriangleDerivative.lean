import CutFour.Sic.Origin
import CutFour.Sic.Deviation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiating off-diagonal entries, triangle products and minors -/

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate
open Complex (I)
namespace CutSic.Tangent

private theorem re_deriv {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) :
    HasDerivAt (fun t => (f t).re) z.re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem im_deriv {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) :
    HasDerivAt (fun t => (f t).im) z.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem norm_deriv {f : ℝ → ℂ} {z : ℂ}
    (h : HasDerivAt f (f 0 * z) 0) (h0 : Complex.normSq (f 0) = 1/4) :
    HasDerivAt (fun t => Complex.normSq (f t)) (z.re / 2) 0 := by
  have he : (f 0 * z).re * (f 0).re + (f 0).re * (f 0 * z).re +
      ((f 0 * z).im * (f 0).im + (f 0).im * (f 0 * z).im) = z.re / 2 := by
    rw [Complex.normSq_apply] at h0
    simp only [Complex.mul_re, Complex.mul_im]
    linear_combination 2 * z.re * h0
  rw [← he]
  exact ((re_deriv h).mul (re_deriv h)).add ((im_deriv h).mul (im_deriv h))

private theorem entry_deriv {C Y : Four} (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3)
    {i j} (h : i ≠ j) :
    HasDerivAt (fun t => path C Y t i j) (path C Y 0 i j * ratio C Y i j) 0 := by
  have hnorm : C i j * conj (C i j) = 1/3 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he _ _ h]
    norm_num
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have hentry : HasDerivAt (fun t : ℝ => ((1 - (t:ℂ)) * C i j + (t:ℂ) * Y i j))
      ((-1) * C i j + 1 * Y i j) 0 :=
    ((ht.const_sub 1).mul_const _).add (ht.mul_const _)
  have h0 : path C Y 0 i j * ratio C Y i j =
      ↑(Real.sqrt 3 / 2 : ℝ) * ((-1) * C i j + 1 * Y i j) := by
    rw [path_off h, ratio, Matrix.of_apply]
    simp only [Complex.ofReal_zero]
    linear_combination 3 * ↑(Real.sqrt 3 / 2 : ℝ) * Y i j * hnorm
  rw [h0]
  simp_rw [path_off h]
  exact hentry.const_mul _

private theorem cyc_deriv {C Y : Four} (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3)
    {i j k} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    HasDerivAt (fun t => cyc (path C Y t) i j k)
      (cyc (path C Y 0) i j k * loopSum (ratio C Y) i j k) 0 := by
  have h1 := entry_deriv (Y := Y) he hij
  have h2 := entry_deriv (Y := Y) he hjk
  have h3 := entry_deriv (Y := Y) he hki
  convert (h1.mul h2).mul h3 using 1 <;> try rfl
  simp only [cyc, loopSum, Pi.mul_apply]
  ring

/-- At a saturated triangle the two real derivatives reduce to its
logarithmic edge sum. The sign is carried by the variable g. -/
theorem triangle_deriv {C Y : Four} (he : ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3)
    (hoff : ∀ i j, i ≠ j → Complex.normSq (path C Y 0 i j) = 1/4)
    {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {g : ℝ}
    (hc : cyc (path C Y 0) i j k = ↑g * I) :
    HasDerivAt (fun t => (cyc (path C Y t) i j k).im)
      (g * (loopSum (ratio C Y) i j k).re) 0 ∧
    HasDerivAt (fun t => face (path C Y t) i j k)
      (-(loopSum (ratio C Y) i j k).re / 2 - 2 * g * (loopSum (ratio C Y) i j k).im) 0 := by
  have hc' := cyc_deriv (Y := Y) he hij hjk hki
  rw [hc] at hc'
  constructor
  · simpa [Complex.mul_im] using im_deriv hc'
  · have h1 := norm_deriv (entry_deriv he hij) (hoff _ _ hij)
    have h2 := norm_deriv (entry_deriv he hjk) (hoff _ _ hjk)
    have h3 := norm_deriv (entry_deriv he hki) (hoff _ _ hki)
    have h := (((h1.add h2).add h3).const_sub 1).add ((re_deriv hc').const_mul 2)
    convert h using 1 <;> try rfl
    simp [loopSum, Complex.mul_re]
    ring

end CutSic.Tangent
