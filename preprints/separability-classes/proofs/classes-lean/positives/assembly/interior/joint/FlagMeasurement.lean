import CompletePositivity

/-!
# The first round reads each local flag

When the local dimension is a multiple of the palette size, the
coordinate projections form a complete instrument. Their tensor
products are the projections onto the joint flag rectangles.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {n q : ℕ}

def serial (n q : ℕ) (l : Fin (n/q)) (a : Fin q) : Fin n :=
  Fin.castLE (Nat.div_mul_le_self n q) (finProdFinEquiv (l, a))

theorem serial_injective (n q : ℕ) :
    Function.Injective (fun p : Fin (n/q) × Fin q => serial n q p.1 p.2) :=
  fun _ _ he => finProdFinEquiv.injective (Fin.castLE_injective _ he)

theorem serial_onto (he : n/q*q = n) (i : Fin n) :
    ∃ l : Fin (n/q), ∃ a : Fin q, serial n q l a = i := by
  have hb := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨serial_injective n q, by simp [he]⟩
  obtain ⟨⟨l, a⟩, ha⟩ := hb.2 i
  exact ⟨l, a, ha⟩

theorem projections_sum (he : n/q*q = n) :
    ∑ l, onImage (serial n q l) = (1 : Operator (Fin n)) := by
  ext i j
  rw [Matrix.sum_apply]
  obtain ⟨l, a, rfl⟩ := serial_onto he i
  rw [Fintype.sum_eq_single l]
  · rw [onImage, diagonal_apply, mark_of (Set.mem_range_self a), Complex.ofReal_one,
      Matrix.one_apply]
  · intro m hm
    have hn : serial n q l a ∉ Set.range (serial n q m) := by
      rintro ⟨b, hb⟩
      exact hm (congrArg Prod.fst
        (serial_injective n q (a₁ := (m,b)) (a₂ := (l,a)) hb))
    rw [onImage, diagonal_apply, mark_not hn, Complex.ofReal_zero, ite_self]

variable {α : Type} {d : α → ℕ}

def FullSlots (d : α → ℕ) (q : ℕ) := ∀ i, d i / q * q = d i

abbrev FlagOut (d : α → ℕ) (q : ℕ) : α → Type := fun i => Fin (d i / q)

def measure (d : α → ℕ) (q : ℕ) : Instrument d (FlagOut d q) :=
  fun i l => onImage (serial (d i) q l)

theorem measure_complete (he : FullSlots d q) : Complete (measure d q) := by
  intro i
  rw [← projections_sum (he i)]
  apply sum_congr rfl
  intro l _
  rw [measure, (onImage_psd _).isHermitian.eq, onImage_square]

variable [Fintype α] [DecidableEq α]

theorem measure_branch (l : Flag d q) :
    branch (measure d q) l = onImage (includeWord (slot d q l)) := by
  classical
  ext u v
  rw [branch, tensor_apply]
  by_cases huv : u = v
  · subst v
    simp only [measure, onImage, diagonal_apply_eq, mark, apply_ite Complex.ofReal,
      Complex.ofReal_zero, Complex.ofReal_one, Fintype.prod_ite_zero, prod_const_one]
    have hs : u ∈ Set.range (includeWord (slot d q l)) ↔
        ∀ i, u i ∈ Set.range (serial (d i) q (l i)) :=
      includeWord_range _ _
    split
    · next h => exact (if_pos (hs.mpr h)).symm
    · next h => exact (if_neg (mt hs.mp h)).symm
  · rw [onImage, diagonal_apply, if_neg huv]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact prod_eq_zero (mem_univ i) (by simp [measure, onImage, hi])

theorem project_sum (he : FullSlots d q) :
    ∑ l : Flag d q, onImage (includeWord (slot d q l)) = 1 := by
  rw [← complete_tensor (measure_complete he)]
  apply sum_congr rfl
  intro l _
  rw [measure_branch, (onImage_psd _).isHermitian.eq, onImage_square]

end
end PartitionClasses.Labels
