import Witness
import OrbitProduct

/-!
# Nonnegativity of the witness

The complex trace pairing is nonnegative on the full mixed cone.
The proof handles every generator, followed by conic extension.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ} {H : Ideal α}
  {P : Setoid α}

theorem W_projector (f : Fits H q) (x : Color α q → ℂ) :
    (W f * projector x).trace =
      ((((q:ℝ)-1) * (∑ a, ‖x (solid α a)‖^2) +
        (∑ σ : Peak H, ∑ a, ‖x (orbit f σ a)‖^2) -
        ‖∑ a, x (solid α a)‖^2 : ℝ) : ℂ) := by
  have he : (∑ a, ∑ b, projector x (solid α a) (solid α b)) =
      ((‖∑ a, x (solid α a)‖^2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [projector_entry, Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  rw [W_pair, he]
  simp only [projector_entry, Complex.star_def, Complex.mul_conj, Complex.sq_norm,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_sum]

theorem W_product_nonneg (h : Proper H) (f : Fits H q) (hp : P ∈ H.val)
    {x : Color α q → ℂ} (hx : BlockProduct (d := uniform α q) P x) :
    0 ≤ (W f * projector x).trace := by
  rw [W_projector]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (coherence_bound h f hp hx), rfl⟩

def halfspace {ι : Type} [Fintype ι] (T : Operator ι) : PointedCone ℝ (Operator ι) where
  carrier := {B | 0 ≤ (T * B).trace}
  zero_mem' := by simp
  add_mem' := by
    intro B D hb hd
    change 0 ≤ (T * (B + D)).trace
    rw [mul_add, trace_add]
    exact add_nonneg hb hd
  smul_mem' := by
    rintro ⟨r, hr⟩ B hb
    change 0 ≤ (T * (r • B)).trace
    rw [Matrix.mul_smul, trace_smul]
    exact smul_nonneg hr hb

theorem W_nonneg (h : Proper H) (f : Fits H q)
    {B : Space α q} (hb : B ∈ mixed (uniform α q) H) :
    0 ≤ (W f * B).trace := by
  suffices he : mixed (uniform α q) H ≤ halfspace (W f) from he hb
  apply Submodule.span_le.mpr
  rintro B ⟨P, hp, x, hx, rfl⟩
  exact W_product_nonneg h f hp hx

theorem W_profile_nonneg (h : Proper H) (f : Fits H q)
    {B : Space α q} (hb : H ∈ profile (pure (uniform α q)) B) :
    0 ≤ (W f * B).trace :=
  W_nonneg h f (profile_mixed hb)

theorem noise_lower (h : Proper H) (f : Fits H q) {ε : ℝ}
    (hb : X H q + ε • (1 : Space α q) ∈ mixed (uniform α q) H) :
    boundary H q ≤ ε := by
  have ht := W_nonneg h f hb
  rw [W_noise h] at ht
  have hn := (Complex.nonneg_iff.mp ht).1
  rw [Complex.ofReal_re] at hn
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide) (f.two h))
  exact (div_le_iff₀ (gap_pos h f)).mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hq))

theorem X_excluded (h : Proper H) (f : Fits H q) :
    X H q ∉ mixed (uniform α q) H := by
  intro hb
  have ht := W_nonneg h f hb
  rw [W_X h] at ht
  have hn := (Complex.nonneg_iff.mp ht).1
  simp only [Complex.neg_re, Complex.natCast_re] at hn
  have hq : (2:ℝ) ≤ q := by exact_mod_cast f.two h
  linarith

end
end PartitionClasses.Labels
