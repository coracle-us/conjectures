import Threshold

/-!
# Unit-trace white-noise threshold

Homogeneous coordinates keep the proof valid at the pure-white
endpoint. The crossing is exact, including equality.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ} {H : Ideal α}

theorem homogeneous_iff (h : Proper H) (t : Tight H q) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a • X H q + b • (1 : Space α q) ∈ mixed (uniform α q) H ↔ a ≤ b * gap H q := by
  constructor
  · intro hm
    have hr := W_nonneg h t.1 hm
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, trace_add, trace_smul,
      trace_smul, W_X h, W_trace, Complex.real_smul, Complex.real_smul] at hr
    have he : (a:ℂ) * -(q:ℂ) + (b:ℂ) * ((q:ℂ) * (gap H q:ℂ)) =
        (((q:ℝ) * (b * gap H q - a) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he] at hr
    have hq : (0:ℝ) < q := by
      exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide) (t.1.two h))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (Complex.nonneg_iff.mp hr).1 hq)
  · intro he
    have hs : a * boundary H q ≤ b := by
      rw [boundary, ← mul_div_assoc, mul_one]
      exact (div_le_iff₀ (gap_pos h t.1)).mpr he
    have hu := Submodule.add_mem _ (PointedCone.smul_mem _ ha (boundary_mixed h t))
      (PointedCone.smul_mem _ (sub_nonneg.mpr hs) (I_mixed H q))
    rwa [smul_add, smul_smul, add_assoc, ← add_smul, add_sub_cancel] at hu

def size (α : Type) [Fintype α] (q : ℕ) : ℝ := (q:ℝ)^Fintype.card α

def white (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) : Space α q :=
  (size α q)⁻¹ • (1 : Space α q)

def noisy (H : Ideal α) (q : ℕ) (p : ℝ) : Space α q :=
  (1-p) • rho H q + p • white α q

def critical (H : Ideal α) (q : ℕ) : ℝ :=
  size α q / (size α q + (N H q:ℝ) * gap H q)

omit [DecidableEq α] [Nonempty α] in
theorem size_pos (h : Proper H) (f : Fits H q) : 0 < size α q := by
  have hq := f.two h
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact pow_pos hp _

omit [Nonempty α] in
theorem white_trace (hp : 0 < size α q) : (white α q).trace = 1 := by
  have hc : (Fintype.card (Color α q) : ℂ) = (size α q : ℂ) := by
    simp [Color, size]
  rw [white, trace_smul, trace_one, hc, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
  exact_mod_cast hp.ne'

omit [Nonempty α] in
theorem noisy_trace (h : Proper H) (f : Fits H q) (p : ℝ) : (noisy H q p).trace = 1 := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  rw [noisy, trace_add, trace_smul, trace_smul, rho_trace h, white_trace (size_pos h f),
    ← add_smul, sub_add_cancel, one_smul]

omit [Nonempty α] in
theorem noisy_density (h : Proper H) (f : Fits H q) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Density (noisy H q p) := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  refine ⟨((rho_density h).1.smul (sub_nonneg.mpr hp.2)).add ?_, noisy_trace h f p⟩
  exact (PosSemidef.one.smul (inv_nonneg.mpr (size_pos h f).le)).smul hp.1

omit [DecidableEq α] [Nonempty α] in
theorem critical_bounds (h : Proper H) (f : Fits H q) :
    0 < critical H q ∧ critical H q < 1 := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  have hn : (0:ℝ) < N H q := by exact_mod_cast N_positive (q := q) h
  have he := mul_pos hn (gap_pos h f)
  have hd := size_pos h f
  exact ⟨div_pos hd (add_pos hd he), (div_lt_one (add_pos hd he)).mpr (lt_add_of_pos_right _ he)⟩

theorem white_iff (h : Proper H) (t : Tight H q) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    H ∈ profile (pure (uniform α q)) (noisy H q p) ↔ critical H q ≤ p := by
  have hq := t.1.two h
  let : NeZero q := ⟨by omega⟩
  have hn : (0:ℝ) < N H q := by exact_mod_cast N_positive (q := q) h
  have hd := size_pos h t.1
  have hg := gap_pos h t.1
  rw [profile_iff_mixed (noisy_trace h t.1 p), noisy, rho, white, smul_smul, smul_smul,
    homogeneous_iff h t (mul_nonneg (sub_nonneg.mpr hp.2) (inv_nonneg.mpr hn.le)),
    critical, div_le_iff₀ (add_pos hd (mul_pos hn hg))]
  field_simp
  constructor <;> intro he <;> linarith

end
end PartitionClasses.Labels
