import Rect.Bridge
import Rect.Criterion

/-!
# Minimum complex rank with two maximally mixed marginals

The lower bound holds for every matrix. A positive semidefinite
trace-one matrix attains equality in all positive dimensions.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Rect
open Matrix
open scoped ComplexOrder

variable {a b r : ℕ}

theorem Uniform.obstruction {M : Bip a b} (h : Uniform M)
    (ha : 0 < a) (hb : 0 < b) : Admissible a b M.rank :=
  (feasible_iff ha hb).mp (h.feasible hb)

theorem rank_lower (ha : 0 < a) (hb : 0 < b) (M : Bip a b) (h : Uniform M) :
    threshold a b ≤ M.rank :=
  (threshold_le ha hb).mpr (h.obstruction ha hb)

theorem attained (ha : 0 < a) (hb : 0 < b) :
    ∃ M : Bip a b, Uniform M ∧ M.PosSemidef ∧ M.trace = 1 ∧ M.rank = threshold a b := by
  obtain ⟨M,hM,⟨hp,ht⟩,hr⟩ := (isometric_threshold ha hb).matrix ha hb
  exact ⟨M,hM,hp,ht,le_antisymm hr (rank_lower ha hb M hM)⟩

/-- A single statement for the unrestricted lower bound and positive attainment. -/
theorem minimum_rank (ha : 0 < a) (hb : 0 < b) :
    (∀ M : Bip a b, Uniform M → (a^2+b^2-(a.gcd b)^2) ⌈/⌉ (a*b) ≤ M.rank) ∧
    (∃ M : Bip a b, Uniform M ∧ M.PosSemidef ∧ M.trace = 1 ∧
      M.rank = (a^2+b^2-(a.gcd b)^2) ⌈/⌉ (a*b)) :=
  ⟨rank_lower ha hb,attained ha hb⟩

theorem matrix_iff (ha : 0 < a) (hb : 0 < b) :
    (∃ M : Bip a b, Uniform M ∧ M.rank ≤ r) ↔
      a^2+b^2 ≤ r*a*b+(a.gcd b)^2 := by
  constructor
  · rintro ⟨M,hM,hr⟩
    exact (threshold_le ha hb).mp ((rank_lower ha hb M hM).trans hr)
  · intro he
    obtain ⟨M,hM,_,hr⟩ := ((isometric_iff ha hb).mpr he).matrix ha hb
    exact ⟨M,hM,hr⟩

theorem state_iff (ha : 0 < a) (hb : 0 < b) :
    (∃ M : Bip a b, Uniform M ∧ M.PosSemidef ∧ M.trace = 1 ∧ M.rank ≤ r) ↔
      a^2+b^2 ≤ r*a*b+(a.gcd b)^2 := by
  constructor
  · rintro ⟨M,hM,_,_,hr⟩
    exact (matrix_iff ha hb).mp ⟨M,hM,hr⟩
  · intro he
    obtain ⟨M,hM,⟨hp,ht⟩,hr⟩ := ((isometric_iff ha hb).mpr he).matrix ha hb
    exact ⟨M,hM,hp,ht,hr⟩

theorem threshold_symm (a b : ℕ) : threshold a b = threshold b a := by
  unfold threshold
  rw [Nat.gcd_comm a b,add_comm (a^2),mul_comm a b]

theorem threshold_edge (ha : 0 < a) (hr : 0 < r) : threshold a (r*a) = r := by
  have hb := Nat.mul_pos hr ha
  apply le_antisymm ((threshold_le ha hb).mpr (admissible_edge rfl))
  exact Nat.le_of_mul_le_mul_right (((threshold_le ha hb).mp le_rfl).width ha hb) ha

theorem threshold_square (ha : 0 < a) : threshold a a = 1 := by
  simpa using threshold_edge ha (show 0 < 1 by decide)

theorem threshold_one (hb : 0 < b) : threshold 1 b = b := by
  simpa using threshold_edge (show 0 < 1 by decide) hb

theorem three_five :
    (5:ℕ) ⌈/⌉ 3 = 2 ∧
    (∀ M : Bip 3 5, Uniform M → 3 ≤ M.rank) ∧
    (∃ M : Bip 3 5, Uniform M ∧ M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 3) := by
  refine ⟨width_three_five,?_,?_⟩
  · intro M hM
    simpa only [threshold_three_five] using rank_lower (by decide) (by decide) M hM
  · simpa only [threshold_three_five] using attained (a := 3) (b := 5) (by decide) (by decide)

end Rect
