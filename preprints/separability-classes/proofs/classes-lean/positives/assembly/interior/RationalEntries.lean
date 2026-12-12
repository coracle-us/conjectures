import OpenClass

/-!
# Matrices over the Gaussian rationals

Entrywise approximation is carried out in the ambient matrix space.
A continuous affine correction will restore the Hermitian and trace
constraints while preserving rational real and imaginary parts.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

def Gaussian (z : ℂ) := ∃ a b : ℚ, z.re = (a:ℝ) ∧ z.im = (b:ℝ)

theorem Gaussian.zero : Gaussian 0 := ⟨0, 0, by simp⟩
theorem Gaussian.one : Gaussian 1 := ⟨1, 0, by simp⟩

theorem Gaussian.add {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z+w) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  exact ⟨a+c, b+d, by simp [ha, hb, hc, hd]⟩

theorem Gaussian.conj {z : ℂ} (h : Gaussian z) : Gaussian (star z) := by
  obtain ⟨a, b, ha, hb⟩ := h
  exact ⟨a, -b, by simp [ha, hb]⟩

theorem Gaussian.scale {z : ℂ} (h : Gaussian z) {t : ℝ} (ht : ∃ r : ℚ, t = (r:ℝ)) :
    Gaussian (t • z) := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨r, rfl⟩ := ht
  exact ⟨r*a, r*b, by simp [ha, hb]⟩

theorem gaussian_near (z : ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℂ, Gaussian w ∧ ‖w-z‖ < ε := by
  obtain ⟨a, ha⟩ := exists_rat_near z.re (half_pos he)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (half_pos he)
  let w : ℂ := ⟨a, b⟩
  refine ⟨w, ⟨a, b, rfl, rfl⟩, ?_⟩
  rw [norm_sub_rev]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_lt_add ha hb).trans_eq (add_halves ε))

variable {ι : Type}

def RationalMatrix (B : Operator ι) := ∀ i j, Gaussian (B i j)

theorem rational_single [DecidableEq ι] (i : ι) :
    RationalMatrix (Matrix.single i i 1 : Operator ι) := by
  intro j k
  rw [Matrix.single_apply]
  split
  · exact Gaussian.one
  · exact Gaussian.zero

variable [Fintype ι]

theorem RationalMatrix.trace_re {B : Operator ι} (h : RationalMatrix B) :
    ∃ a : ℚ, B.trace.re = (a:ℝ) := by
  choose a b ha hb using h
  exact ⟨∑ i, a i i, by simp only [trace, diag_apply, Complex.re_sum, ha, Rat.cast_sum]⟩

theorem rational_near (B : Operator ι) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Operator ι, RationalMatrix A ∧ dist A B < ε := by
  choose a ha hb using (fun i j => gaussian_near (B i j) he)
  refine ⟨Matrix.of a, ha, ?_⟩
  rw [dist_eq_norm, Matrix.norm_lt_iff he]
  exact hb

theorem rational_open {s : Set (Operator ι)} (ho : IsOpen s) (hn : s.Nonempty) :
    ∃ B ∈ s, RationalMatrix B := by
  obtain ⟨A, ha⟩ := hn
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp ho A ha
  obtain ⟨B, hb, hd⟩ := rational_near A he
  exact ⟨B, hs (Metric.mem_ball.mpr hd), hb⟩

end
end PartitionClasses.Labels
