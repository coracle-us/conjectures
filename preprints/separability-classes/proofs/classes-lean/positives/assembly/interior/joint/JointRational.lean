import JointInside

/-!
# Real rational entries

The joint states use precisely the original zero-one atoms and rational
weights. All projections onto disjoint flag rectangles preserve the
real rational coordinate field.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Joint
noncomputable section
open Matrix Finset

variable {ι β : Type}

def RealEntries (A : Operator ι) := ∀ i j, ∃ r : ℚ, A i j = (r:ℂ)

theorem RealEntries.one [DecidableEq ι] : RealEntries (1 : Operator ι) := by
  intro i j
  by_cases h : i = j
  · subst j
    exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

theorem RealEntries.add {A B : Operator ι} (ha : RealEntries A) (hb : RealEntries B) :
    RealEntries (A+B) := by
  intro i j
  obtain ⟨a, h⟩ := ha i j
  obtain ⟨b, g⟩ := hb i j
  exact ⟨a+b, by rw [Matrix.add_apply, h, g, Rat.cast_add]⟩

theorem RealEntries.smul {A : Operator ι} (ha : RealEntries A)
    {t : ℝ} (ht : ∃ b : ℚ, t = (b:ℝ)) : RealEntries (t • A) := by
  intro i j
  obtain ⟨a, h⟩ := ha i j
  obtain ⟨b, rfl⟩ := ht
  exact ⟨b*a, by rw [Matrix.smul_apply, Complex.real_smul, h, Complex.ofReal_ratCast,
    Rat.cast_mul]⟩

theorem RealEntries.sum [Fintype β] {F : β → Operator ι} (hf : ∀ b, RealEntries (F b)) :
    RealEntries (∑ b, F b) := by
  intro i j
  choose r hr using fun b => hf b i j
  exact ⟨∑ b, r b, by rw [Matrix.sum_apply, Rat.cast_sum]; exact sum_congr rfl fun b _ => hr b⟩

variable {α : Type} {d e : α → ℕ} {q : ℕ}

theorem RealEntries.place [∀ i, NeZero (d i)] {A : Op d} (ha : RealEntries A) (c : Coord d e) :
    RealEntries (Labels.place c A) := by
  intro u v
  by_cases he : u ∈ Set.range (includeWord c) ∧ v ∈ Set.range (includeWord c)
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := he
    rw [place_inside]
    exact ha _ _
  · exact ⟨0, by rw [place_outside c A _ _ he, Rat.cast_zero]⟩

theorem atom_real (H : Ideal α) (q : ℕ) : RealEntries (rho H q) := by
  apply RealEntries.smul _ ⟨(N H q:ℚ)⁻¹, by simp⟩
  intro u v
  rcases X_binary H u v with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

variable [Fintype α]

def rationalFraction (α : Type) [Fintype α] (q : ℕ) : ℚ :=
  1 / (2 * (1 + (count α:ℚ) * (q:ℚ)^Fintype.card α *
    ((q:ℚ) - 2 + Nat.card (Setoid α))))

theorem fraction_cast (α : Type) [Fintype α] (q : ℕ) :
    fraction α q = (rationalFraction α q:ℝ) := by
  simp [fraction, cost, size, upperGap, rationalFraction]

variable [DecidableEq α]

theorem data_real (U : Set (Ideal α)) (H : Index α) (q : ℕ) : RealEntries (data U H q) := by
  unfold data
  split
  · exact RealEntries.one.smul ⟨((q:ℚ)^Fintype.card α)⁻¹, by simp [size]⟩
  · exact atom_real _ _

variable [NeZero q]

theorem source_real (c : Assignment d q) (U : Set (Ideal α)) : RealEntries (source c U) := by
  refine RealEntries.smul ?_ ⟨(count α:ℚ)⁻¹, by simp⟩
  exact RealEntries.sum fun H => (data_real U H q).place (slot d q (c H))

theorem state_real (c : Assignment d q) (U : Set (Ideal α)) : RealEntries (state c U) := by
  rw [state, dilute, fraction_cast]
  exact ((source_real c U).smul ⟨1 - rationalFraction α q, by simp⟩).add
    (RealEntries.one.smul ⟨rationalFraction α q / (ambient d:ℚ), by simp⟩)

end
end PartitionClasses.Labels.Joint
