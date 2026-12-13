import Pencils.NarrowArray
import Pencils.NarrowShift

/-! Rank inequalities forcing at most one remaining dimension after shortening. -/
noncomputable section
namespace Pencils
open Module (finrank)
open Narrowing

theorem narrow_pair {ι H : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ι → ℕ} {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H} {i j : ι}
    (h : Shifts m g A) (hne : i ≠ j) (ha : 2 ≤ m i) (hb : 2 ≤ m j)
    (hr : finrank ℝ H + 2 < 2*(m i + m j))
    (hd : finrank ℝ (domain m g j) ≤ finrank ℝ (domain m g i)) :
    Narrow m g i j := by
  by_contra hn
  have hg : finrank ℝ (corner m g i j) + 2 ≤ finrank ℝ (domain m g j) := by
    unfold Narrow at hn
    omega
  have hh := two_shift_bound H (Set.Iic m) ha (show 1 ≤ m j by omega) (A i) (A j)
    (grid m g i j) (horizontal h hne) (vertical h)
    (by rw [corner_eq hne,domain_right hne]; exact hg)
    (by rw [corner_eq hne,domain_left hne]; exact hg.trans hd)
  omega

theorem narrow_single_core {ι H : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ι → ℕ} {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H} {i j : ι}
    (h : Shifts m g A) (hne : i ≠ j)
    (hr : finrank ℝ H < 2*(m i + 1)) : Narrow m g i j := by
  by_contra hn
  have hg : finrank ℝ (corner m g i j) + 2 ≤ finrank ℝ (domain m g j) := by
    unfold Narrow at hn
    omega
  apply not_le_of_gt hr
  apply single_rank_bound (horizontal h hne)
  change finrank ℝ (box (grid m g i j) (m i) (m j)) + 2 ≤
    finrank ℝ (box (grid m g i j) (m i + 1) (m j))
  rw [corner_eq hne,domain_right hne]
  exact hg

theorem narrow_single {ι H : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ι → ℕ} {g : (ι → ℕ) → H} {A : ι → Module.End ℝ H} {i j : ι}
    (h : Shifts m g A) (hne : i ≠ j) (ha : 1 ≤ m i) (hb : 1 ≤ m j)
    (hr : finrank ℝ H < 2*(m i + 1)) : Narrow m g i j := by
  -- Keep the positive-degree interface used by the induction.
  exact (fun (_ : 1 ≤ m i) (_ : 1 ≤ m j) ↦ narrow_single_core h hne hr) ha hb

end Pencils
