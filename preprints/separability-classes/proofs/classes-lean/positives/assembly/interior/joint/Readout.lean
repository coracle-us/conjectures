import FlagMeasurement

/-!
# Reading one joint flag

Compressing to a rectangle and extending by zero is precisely the
unnormalized postmeasurement branch. On the identity the branches
are the orthogonal flag projections.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] {d e : α → ℕ}

theorem compress_project [∀ i, NeZero (d i)] (c : Coord d e) (A : Op e) :
    sandwich (onImage (includeWord c)) A = place c (readBlock c A) := by
  ext u v
  rw [sandwich_apply, (onImage_psd _).isHermitian.eq, onImage, mul_diagonal, diagonal_mul]
  by_cases hu : u ∈ Set.range (includeWord c)
  · by_cases hv : v ∈ Set.range (includeWord c)
    · rw [mark_of hu, mark_of hv, Complex.ofReal_one, one_mul, mul_one]
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [place_inside, read_entry]
    · rw [place_outside _ _ _ _ (fun h => hv h.2), mark_not hv, Complex.ofReal_zero, mul_zero]
  · rw [place_outside _ _ _ _ (fun h => hu h.1), mark_not hu, Complex.ofReal_zero, zero_mul,
      zero_mul]

theorem place_one [∀ i, NeZero (d i)] (c : Coord d e) :
    place c 1 = onImage (includeWord c) := by
  rw [← read_one c, ← compress_project, sandwich_apply, mul_one,
    (onImage_psd _).isHermitian.eq, onImage_square]

variable {q : ℕ} [NeZero q]

theorem measured (l : Flag d q) (A : Op d) :
    sandwich (branch (measure d q) l) A = place (slot d q l) (readBlock (slot d q l) A) := by
  rw [measure_branch, compress_project]

theorem place_sum_one (he : FullSlots d q) :
    ∑ l : Flag d q, place (slot d q l) 1 = 1 := by
  simp only [place_one]
  exact project_sum he

theorem read_slot_sum (l : Flag d q) (B : Flag d q → Space α q) :
    readBlock (slot d q l) (∑ t, place (slot d q t) (B t)) = B l :=
  read_assemble (Function.Embedding.refl (Flag d q)) B l

end
end PartitionClasses.Labels
