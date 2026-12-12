import ResetLocal

/-!
# Exact action of the uniform reset

Summing the local reset outcomes gives the block trace times the
maximally mixed data state on each measured flag. The formula holds
for all operators, including off-diagonal matrix units.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {q : ℕ}

def depolarize (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) :
    Space α q →ₗ[ℂ] Space α q where
  toFun B := B.trace • white α q
  map_add' _ _ := by rw [trace_add, add_smul]
  map_smul' _ _ := by rw [trace_smul, smul_eq_mul, smul_smul]; rfl

theorem depolarize_apply (B : Space α q) :
    depolarize α q B = B.trace • white α q := rfl

theorem white_complex (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) :
    white α q = (size α q:ℂ)⁻¹ • (1 : Space α q) := by
  ext i j
  rw [white, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_inv, smul_eq_mul]

theorem reset_single (l : Flag d q) (u v : Color α q) (A : Op d) :
    sandwich (branch (resetFamily d q) (outcome d q (l,u,v))) A =
      ((readBlock (slot d q l) A v v) * (size α q:ℂ)⁻¹) •
      Matrix.single (includeWord (slot d q l) u) (includeWord (slot d q l) u) 1 := by
  rw [reset_branch, sandwich_apply, conjTranspose_single, single_mul_mul_single,
    Matrix.smul_single, smul_eq_mul, mul_one, read_entry]
  have he : star (amplitude q ^ Fintype.card α) * amplitude q ^ Fintype.card α =
      (size α q:ℂ)⁻¹ := by
    rw [star_pow, ← mul_pow, amplitude_sq, size, Complex.ofReal_pow,
      Complex.ofReal_natCast, inv_pow]
  rw [← he]
  congr 1
  ring

variable [NeZero q]

theorem data_size_pos (α : Type) [Fintype α] {q : ℕ} [NeZero q] :
    0 < size α q :=
  pow_pos (by exact_mod_cast NeZero.pos q : (0:ℝ) < q) _

theorem depolarize_trace (B : Space α q) :
    (depolarize α q B).trace = B.trace := by
  rw [depolarize_apply, trace_smul, white_trace (data_size_pos _), smul_eq_mul, mul_one]

theorem depolarize_one (α : Type) [Fintype α] [DecidableEq α] {q : ℕ} [NeZero q] :
    depolarize α q 1 = 1 := by
  have hc : (Fintype.card (Color α q):ℂ) = (size α q:ℂ) := by simp [Color, size]
  have hp : (size α q:ℂ) ≠ 0 := by exact_mod_cast (data_size_pos α (q := q)).ne'
  rw [depolarize_apply, trace_one, hc, white_complex, smul_inv_smul₀ hp]

theorem depolarize_white (α : Type) [Fintype α] [DecidableEq α] {q : ℕ} [NeZero q] :
    depolarize α q (white α q) = white α q := by
  rw [depolarize_apply, white_trace (data_size_pos _), one_smul]

theorem reset_sum_pair (l : Flag d q) (A : Op d) :
    (∑ u, ∑ v, sandwich (branch (resetFamily d q) (outcome d q (l,u,v))) A) =
      place (slot d q l) (depolarize α q (readBlock (slot d q l) A)) := by
  rw [depolarize_apply, white_complex, smul_smul, map_smul, place_one,
    ← image_sum_single (includeWord_injective _), Finset.smul_sum]
  apply sum_congr rfl
  intro u _
  simp only [reset_single, ← sum_smul, ← Finset.sum_mul, trace, diag_apply]

def flush (d : α → ℕ) (q : ℕ) : Channel d :=
  stage (resetFamily d q) (fun _ => LinearMap.id)

theorem flush_locc (he : FullSlots d q) : FiniteLOCC d (flush d q) :=
  .round _ (reset_complete he) _ (fun _ => .skip)

theorem flush_apply (q : ℕ) [NeZero q] (A : Op d) :
    flush d q A = ∑ l : Flag d q, place (slot d q l)
      (depolarize α q (readBlock (slot d q l) A)) := by
  rw [flush, stage_apply, ← Equiv.sum_comp (outcome d q), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type]
  exact reset_sum_pair l A

theorem flush_place (l : Flag d q) (B : Space α q) :
    flush d q (place (slot d q l) B) = place (slot d q l) (depolarize α q B) := by
  rw [flush_apply, Fintype.sum_eq_single l]
  · rw [read_place]
  · intro m hm
    rw [read_other hm, map_zero, map_zero]

end
end PartitionClasses.Labels
