import Pencils.Skew
import Pencils.Spaces

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


variable {m x : ι → ℕ} {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H}
    {i j : ι} {T : Module.End ℝ H}

omit [Fintype ι] in
theorem short_inc_le (hx : Short m i x) : inc i x ≤ m := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [inc, Function.update_self] using Nat.succ_le_of_lt hx.2
  · simpa only [inc, Function.update_of_ne h] using hx.1 j

omit [Fintype ι] in
theorem short_inc_other (hne : i ≠ j) (hx : Short m i x) (hy : Short m j x) :
    Short m j (inc i x) :=
  ⟨short_inc_le hx, by simpa only [inc, Function.update_of_ne hne.symm] using hy.2⟩

omit [Fintype ι] in
theorem inc_swap (hne : i ≠ j) (x : ι → ℕ) :
    inc i (inc j x) = inc j (inc i x) := by
  funext k
  by_cases h : k = i
  · subst k
    simp [inc, hne]
  · by_cases h' : k = j
    · subst k
      simp [inc, hne.symm]
    · simp [inc, h, h']

omit [FiniteDimensional ℝ H] [DecidableEq ι] [Fintype ι] in
theorem dom_basic (g : (ι → ℕ) → H) (hx : Short m i x) :
    g x ∈ domain m g i :=
  Submodule.subset_span ⟨x,hx,rfl⟩

omit [FiniteDimensional ℝ H] [DecidableEq ι] [Fintype ι] in
theorem corner_le (m : ι → ℕ) (g : (ι → ℕ) → H) (i j : ι) :
    corner m g i j ≤ domain m g j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact dom_basic g hx.2

omit [FiniteDimensional ℝ H] [Fintype ι] in
theorem corner_image (h : Shifts m g A) (hne : i ≠ j) :
    ∀ z ∈ corner m g i j, A i z ∈ domain m g j := by
  change corner m g i j ≤ (domain m g j).comap (A i)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change A i (g x) ∈ domain m g j
  rw [(h i).2 x hx.1]
  exact dom_basic g (short_inc_other hne hx.1 hx.2)

omit [FiniteDimensional ℝ H] [Fintype ι] in
theorem corner_commute (h : Shifts m g A) (hne : i ≠ j) :
    ∀ z ∈ corner m g i j, A i (A j z) = A j (A i z) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    rw [(h j).2 x hx.2, (h i).2 x hx.1,
      (h i).2 _ (short_inc_other hne.symm hx.2 hx.1),
      (h j).2 _ (short_inc_other hne hx.1 hx.2), inc_swap hne]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

omit [Fintype ι] in
theorem FilterOf.transfer (ht : FilterOf (A i) T) (h : Shifts m g A)
    (hne : i ≠ j) (hd : Narrow m g i j) : Along m g T j := by
  intro x y hx hy
  rw [← (h j).2 x hx, ← (h j).2 y hy]
  exact ht.preserve (A j) (h i).1 (h j).1 (corner_le _ _ _ _) hd
    (corner_image h hne) (corner_commute h hne) _ (dom_basic g hx) _ (dom_basic g hy)

omit [FiniteDimensional ℝ H] [Fintype ι] in
theorem FilterOf.own (ht : FilterOf (A i) T) (h : Shifts m g A) :
    Along m g T i := by
  intro x y hx hy
  rw [← (h i).2 x hx, ← (h i).2 y hy]
  change ⟪(T * A i) (g x),g y⟫ = _
  rw [ht.comm.eq,Module.End.mul_apply, (h i).1]

end Pencils
