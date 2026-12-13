import Pencils.SharpGridModel
import Pencils.Threshold

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


variable {m : ι → ℕ} {r : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem below_down (h : Below m r) {s : ℕ} (hs : s ≤ r) : Below m s := by
  exact ⟨fun i j hij hi hj => lt_of_le_of_lt (Nat.add_le_add_right hs 2) (h.1 i j hij hi hj),
    fun i j k hij hjk hik =>
      lt_of_le_of_lt (Nat.add_le_add_right hs 2) (h.2 i j k hij hjk hik)⟩

/-- The non-strict side of the combinatorial bound always contains an active
pair or a triple with two singletons. -/
theorem obstruction_in_box
    (hm : ∀ i, 1 ≤ m i)
    (hp : ∀ i j, i ≠ j → 2 ≤ m i → 2 ≤ m j → Sharp.AtRank m (2*(m i+m j)-2))
    (ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 1 ≤ m i → m j=1 → m k=1 →
       Sharp.AtRank m (2*m i+2))
    (h : ¬ Below m r) : ∃ s ≤ r, Sharp.AtRank m s := by
  classical
  by_cases hpair : ∀ i j, i ≠ j → 2 ≤ m i → 2 ≤ m j → r + 2 < 2*(m i + m j)
  · have e : ¬ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → r + 2 < 2*(m i + m j + m k) :=
      fun he => h ⟨hpair,he⟩
    push Not at e
    obtain ⟨i,j,k,hij,hjk,hik,hr⟩ := e
    have hi := hm i
    have hj := hm j
    have hk := hm k
    by_cases hi' : 2 ≤ m i
    · have ej : m j = 1 := by have := hpair i j hij hi'; omega
      have ek : m k = 1 := by have := hpair i k hik hi'; omega
      exact ⟨2*m i+2,by omega,ht i j k hij hjk hik hi ej ek⟩
    · have ei : m i = 1 := by omega
      by_cases hj' : 2 ≤ m j
      · have ek : m k = 1 := by have := hpair j k hjk hj'; omega
        exact ⟨2*m j+2,by omega,ht j i k (Ne.symm hij) hik hjk hj ei ek⟩
      · have ej : m j = 1 := by omega
        exact ⟨2*m k+2,by omega,ht k i j (Ne.symm hik) hij (Ne.symm hjk) hk ei ej⟩
  · push Not at hpair
    obtain ⟨i,j,hij,hi,hj,hr⟩ := hpair
    exact ⟨2*(m i+m j)-2,by omega,hp i j hij hi hj⟩

/-- A matrix failing to admit a real representation cannot have a smaller rank. -/
theorem obstruction_not_below (hm : ∀ i, 1 ≤ m i) (hr : Sharp.AtRank m r) :
    ¬ Below m r := by
  obtain ⟨M,hs,hh,rfl,hno⟩ := hr
  intro hb
  exact hno ⟨M.rank,real_threshold m M hm hs hh hb⟩

end Pencils
