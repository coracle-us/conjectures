import Pencils.Ceiling
import Pencils.Inverse
import Pencils.SharpLift

noncomputable section
open scoped RealInnerProductSpace ComplexOrder
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


variable {m : ι → ℕ} {r : ℕ}

/-- The end of the guaranteed rank interval contains a real obstruction. -/
theorem real_failure_le (hm : ∀ i, 1 ≤ m i) (hn : ¬ Below m r) :
    ∃ s ≤ r, Sharp.AtRank m s :=
  obstruction_in_box hm (Sharp.pair_at m) (Sharp.triple_at m) hn

theorem real_first_failure (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i)
    (hn : ¬ Below m r) (small : ∀ s, s < r → Below m s) : Sharp.AtRank m r := by
  obtain ⟨s,hs,hw⟩ := real_failure_le hm hn
  rcases hs.eq_or_lt with e|e
  · exact e ▸ hw
  · exact False.elim (obstruction_not_below hm hw (small s e))

/-- There is a matrix with no finite positive phase representation at the
first rank excluded by the explicit inequalities, whenever that rank exists. -/
theorem first_failure (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i)
    (hn : ¬ Below m r) (small : ∀ s, s < r → Below m s) :
    ∃ T : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef ∧ MatrixToeplitz m T ∧ T.rank = r ∧ ¬ CircleSum m T :=
  toeplitz_at_rank (real_first_failure m r hm hn small)

/-- A sharp characterization, including boxes where every rank works.
The negative direction concerns rank at most r, not each larger rank. -/
theorem exact_threshold (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ T : Matrix (Grid m) (Grid m) ℂ,
      T.PosSemidef → MatrixToeplitz m T → T.rank ≤ r → CircleSum m T := by
  constructor
  · intro hb T hp ht hr
    exact ⟨T.rank,toeplitz_threshold m T hm hp ht (below_down hb hr)⟩
  · intro h
    by_contra hn
    obtain ⟨s,hs,hw⟩ := real_failure_le hm hn
    obtain ⟨T,hp,ht,hr,hno⟩ := toeplitz_at_rank hw
    exact hno (h T hp ht (hr.le.trans hs))

theorem exact_real_threshold (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ M : Matrix (Grid m) (Grid m) ℝ,
      M.PosSemidef → MatrixHankel m M → M.rank ≤ r → RealSum m M := by
  constructor
  · intro hb M hp hh hr
    exact ⟨M.rank,real_threshold m M hm hp hh (below_down hb hr)⟩
  · intro h
    by_contra hn
    obtain ⟨s,hs,M,hp,hh,hr,hno⟩ := real_failure_le hm hn
    exact hno (h M hp hh (hr.le.trans hs))

end Pencils

