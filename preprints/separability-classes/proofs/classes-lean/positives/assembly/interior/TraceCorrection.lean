import RationalEntries

/-!
# Affine rational correction

Hermitianization followed by adjustment of one diagonal entry is a
continuous retraction onto the trace-one Hermitian affine space. It
preserves Gaussian rational entries.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def correct (i : ι) (B : Operator ι) : Operator ι :=
  (1/2 : ℝ) • (B + Bᴴ) + (1 - B.trace.re) • (Matrix.single i i 1 : Operator ι)

theorem correct_continuous (i : ι) : Continuous (correct i) := by
  unfold correct
  have hid : Continuous (fun B : Operator ι => B) := continuous_id
  apply Continuous.add
  · exact (continuous_const (y := (1/2:ℝ))).smul (hid.add hid.matrix_conjTranspose)
  · exact ((continuous_const (y := (1:ℝ))).sub (Complex.continuous_re.comp
      hid.matrix_trace)).smul continuous_const

theorem correct_rational (i : ι) {B : Operator ι} (h : RationalMatrix B) :
    RationalMatrix (correct i B) := by
  intro j k
  rw [correct, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply,
    Matrix.smul_apply]
  obtain ⟨a, ha⟩ := h.trace_re
  exact ((h j k).add (h k j).conj).scale ⟨(1/2:ℚ), by norm_num⟩ |>.add
    ((rational_single i j k).scale ⟨1-a, by simp [ha]⟩)

theorem correct_hermitian (i : ι) (B : Operator ι) : (correct i B).IsHermitian := by
  unfold IsHermitian correct
  simp
  exact add_comm _ _

theorem correct_trace (i : ι) (B : Operator ι) : (correct i B).trace = 1 := by
  have ht : (Matrix.single i i 1 : Operator ι).trace = 1 := by
    simp [trace]
  rw [correct, trace_add, trace_smul, trace_smul, trace_add, trace_conjTranspose, ht,
    Complex.star_def, Complex.add_conj, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem correct_self (i : ι) {B : Operator ι} (hh : B.IsHermitian) (ht : B.trace = 1) :
    correct i B = B := by
  rw [correct, hh.eq, ht, Complex.one_re, sub_self, zero_smul, add_zero, ← two_smul ℝ,
    smul_smul]
  norm_num

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : α → ℕ}
  {U : Set (Ideal α)}

theorem rational_inside (hd : ∀ i, 0 < d i) (h : Realizes d U) :
    ∃ B : Op d, RationalMatrix B ∧ Inside d U B := by
  let i : Word d := fun j => ⟨0, hd j⟩
  obtain ⟨A, ha⟩ := inside_exists hd h
  have ho : IsOpen (correct i ⁻¹' region d U) := isOpen_interior.preimage (correct_continuous i)
  have hn : (correct i ⁻¹' region d U).Nonempty :=
    ⟨A, by rw [Set.mem_preimage, correct_self i ha.1 ha.2.1]; exact ha.2.2⟩
  obtain ⟨B, hb, hr⟩ := rational_open ho hn
  exact ⟨correct i B, correct_rational i hr, correct_hermitian i B, correct_trace i B, hb⟩

end
end PartitionClasses.Labels
