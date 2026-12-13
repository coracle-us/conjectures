import Pencils.RangeTest
import Pencils.Extreme

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


open scoped ComplexOrder
variable {m : ι → ℕ} {T : Matrix (Grid m) (Grid m) ℂ} {R : Matrix (Grid m) (Grid m) ℝ}

/-- Criterion by linear equations on the column space. The competitors need
only be Hermitian and Toeplitz. The multiplier is real. -/
theorem supported_test (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) :
    ¬ CircleSum m T ↔ ∀ P : Matrix (Grid m) (Grid m) ℂ,
      P.IsHermitian → MatrixToeplitz m P → P.mulVecLin.range ≤ T.mulVecLin.range →
      ∃ c : ℝ, P = (c : ℂ) • T :=
  circle_hermitian_iff real_threshold hp ht hm hr hgt

theorem real_supported_test (hm : ∀ i, 1 ≤ m i) (hp : R.PosSemidef) (hh : MatrixHankel m R)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) :
    ¬ RealSum m R ↔ ∀ P : Matrix (Grid m) (Grid m) ℝ,
      P.IsHermitian → MatrixHankel m P → P.mulVecLin.range ≤ R.mulVecLin.range →
      ∃ c : ℝ, P = c • R :=
  real_hermitian_iff real_threshold hp hh hm hr hgt

theorem extreme_iff_failure (hm : ∀ i, 1 ≤ m i) (hp : T.PosSemidef) (ht : MatrixToeplitz m T)
    (hr : Below m (T.rank - 1)) (hgt : 1 < T.rank) :
    Extreme.DecompositionRay (MatrixToeplitz m) T ↔ ¬ CircleSum m T :=
  (circle_decomposition_iff real_threshold hp ht hm hr hgt).symm

theorem real_extreme_iff_failure (hm : ∀ i, 1 ≤ m i) (hp : R.PosSemidef) (hh : MatrixHankel m R)
    (hr : Below m (R.rank - 1)) (hgt : 1 < R.rank) :
    Extreme.DecompositionRay (MatrixHankel m) R ↔ ¬ RealSum m R :=
  (real_decomposition_iff real_threshold hp hh hm hr hgt).symm

omit [Fintype ι] [DecidableEq ι] in
theorem below_three (hm : ∀ i, 1 ≤ m i) : Below m 3 := by
  refine ⟨fun i j _ hi hj ↦ ?_,fun i j k _ _ _ ↦ ?_⟩
  · omega
  · have := hm i
    have := hm j
    have := hm k
    omega

/-- The minimum rank of a higher-rank extreme ray is the same endpoint.
The statement also handles the case with no such rank. -/
theorem no_higher_extreme_iff (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ T : Matrix (Grid m) (Grid m) ℂ, T.PosSemidef → MatrixToeplitz m T →
      1 < T.rank → T.rank ≤ r → ¬ Extreme.DecompositionRay (MatrixToeplitz m) T := by
  constructor
  · intro hb T hp ht hg hl he
    exact (extreme_iff_failure hm hp ht (below_down hb (by omega)) hg).mp he
      ((exact_threshold m r hm).mp hb T hp ht hl)
  · intro h
    by_contra hn
    have hne : ∃ s, ¬ Below m s := ⟨r,hn⟩
    classical
    let s := Nat.find hne
    have hs : ¬ Below m s := Nat.find_spec hne
    have hs' : ∀ t, t < s → Below m t := fun t ht ↦ not_not.mp (Nat.find_min hne ht)
    have hg : 3 < s := lt_of_not_ge fun hle ↦ hs (below_down (below_three hm) hle)
    have hl : s ≤ r := Nat.find_min' hne hn
    obtain ⟨T,hp,ht,hr,hno⟩ := first_failure m s hm hs hs'
    have hgt : 1 < T.rank := by omega
    exact h T hp ht hgt (hr.le.trans hl)
      ((extreme_iff_failure hm hp ht (hs' _ (by omega)) hgt).mpr hno)

/-- Real Hankel index, expressed by absence of higher-rank extreme rays through r. -/
theorem hankel_index (m : ι → ℕ) (r : ℕ) (hm : ∀ i, 1 ≤ m i) :
    Below m r ↔ ∀ T : Matrix (Grid m) (Grid m) ℝ, T.PosSemidef → MatrixHankel m T →
      1 < T.rank → T.rank ≤ r → ¬ Extreme.DecompositionRay (MatrixHankel m) T := by
  constructor
  · intro hb T hp ht hg hl he
    exact (real_extreme_iff_failure hm hp ht (below_down hb (by omega)) hg).mp he
      ((exact_real_threshold m r hm).mp hb T hp ht hl)
  · intro h
    by_contra hn
    have hne : ∃ s, ¬ Below m s := ⟨r,hn⟩
    classical
    let s := Nat.find hne
    have hs : ¬ Below m s := Nat.find_spec hne
    have hs' : ∀ t, t < s → Below m t := fun t ht ↦ not_not.mp (Nat.find_min hne ht)
    have hg : 3 < s := lt_of_not_ge fun hle ↦ hs (below_down (below_three hm) hle)
    have hl : s ≤ r := Nat.find_min' hne hn
    obtain ⟨T,hp,ht,hr,hno⟩ := real_first_failure m s hm hs hs'
    have hgt : 1 < T.rank := by omega
    exact h T hp ht hgt (hr.le.trans hl)
      ((real_extreme_iff_failure hm hp ht (hs' _ (by omega)) hgt).mpr hno)

end Pencils

