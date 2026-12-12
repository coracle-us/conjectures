import Sparse

/-!
# The observable on the atom and on white noise

Its first term counts the constant diagonal, its second counts one
disjoint orbit for each maximal partition, and the final term tests
the entire coherent block. All trace identities hold over ℂ.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} {q : ℕ} {H : Ideal α}

def gap (H : Ideal α) (q : ℕ) : ℝ := q - 2 + (width H : ℝ)

def boundary (H : Ideal α) (q : ℕ) : ℝ := 1 / gap H q

variable [Fintype α]

theorem gap_pos (h : Proper H) (f : Fits H q) : 0 < gap H q := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast f.two h
  have hw : (0:ℝ) < width H := by exact_mod_cast width_pos H
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq) hw

theorem boundary_pos (h : Proper H) (f : Fits H q) : 0 < boundary H q :=
  one_div_pos.mpr (gap_pos h f)

theorem boundary_mul (h : Proper H) (f : Fits H q) :
    boundary H q * gap H q = 1 := one_div_mul_cancel (gap_pos h f).ne'

def W (f : Fits H q) : Space α q :=
  ((q : ℝ) - 1) • C α q + F f - projector (coherent α q)

variable [DecidableEq α]

theorem W_hermitian (f : Fits H q) : (W f).IsHermitian :=
  (((onImage_psd (solid α (q := q))).isHermitian.smul
    (show IsSelfAdjoint ((q : ℝ) - 1) from rfl)).add
      (F_projector f).1.isHermitian).sub (projector_positive _).isHermitian

variable [Nonempty α]

theorem W_pair (f : Fits H q) (B : Space α q) :
    (W f * B).trace =
      ((q : ℂ)-1) * (∑ a, B (solid α a) (solid α a)) +
      (∑ σ : Peak H, ∑ a, B (orbit f σ a) (orbit f σ a)) -
      (∑ a, ∑ b, B (solid α a) (solid α b)) := by
  rw [W, sub_mul, add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    C_pair, F_pair, coherent_pair, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one]

theorem W_X (h : Proper H) (f : Fits H q) : (W f * X H q).trace = -(q : ℂ) := by
  have horbit : ∀ σ a, X H q (orbit f σ a) (orbit f σ a) = 0 := by
    intro σ a
    rw [X_diag h, mark_not (not_not.mpr (orbit_forbidden f σ a)), Complex.ofReal_zero]
  rw [W_pair]
  simp [X_solid, horbit]
  ring

theorem W_trace (f : Fits H q) : (W f).trace = (q : ℂ) * (gap H q : ℂ) := by
  have he := W_pair f 1
  rw [mul_one] at he
  rw [he]
  simp [Matrix.one_apply, solid_injective.eq_iff, gap, width]
  ring

theorem W_noise (h : Proper H) (f : Fits H q) (ε : ℝ) :
    (W f * (X H q + ε • (1 : Space α q))).trace =
      (((q : ℝ) * (ε * gap H q - 1) : ℝ) : ℂ) := by
  rw [mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, W_X h, W_trace,
    Complex.real_smul]
  push_cast
  ring

end
end PartitionClasses.Labels
