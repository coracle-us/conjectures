/-!
# OOOOOOB Version C: Game Rules, Determinacy, and Conjecture 3.1

Exact zero-Mathlib Lean 4.33.1 formalization of Version C of Generalized OOOOOOB
from Alon Danai, Paul Ellis, and Thotsaporn Aek Thanatipanonda,
"Generalizing OOOOOOB", Discrete Math. Lett. 18 (2026), 129-136 (arXiv:2605.23213v1).

A position is modeled as `p : List Nat` (where `0` entries represent empty piles
that cannot be selected). In each move, a player either removes `1` token from
one positive pile (`Step.one`) or removes `1` token from each of two distinct
positive piles (`Step.two`).
-/

namespace OOOOOOB

/-- Total number of tokens in position `p`. -/
def totalTokens : List Nat → Nat
  | [] => 0
  | x :: xs => x + totalTokens xs

theorem totalTokens_nil : totalTokens [] = 0 := rfl

theorem totalTokens_cons (x : Nat) (xs : List Nat) :
    totalTokens (x :: xs) = x + totalTokens xs := rfl

/-- Sum preserved under `List.set`. -/
theorem totalTokens_set (p : List Nat) (i : Nat) (hi : i < p.length) (v : Nat) :
    totalTokens (p.set i v) + p[i] = totalTokens p + v := by
  induction p generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, totalTokens]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, totalTokens]
      have h' := ih k (Nat.lt_of_succ_lt_succ hi)
      omega

theorem totalTokens_set_dec (p : List Nat) (i : Nat) (hi_lt : i < p.length) (hi : p[i] > 0) :
    totalTokens (p.set i (p[i] - 1)) + 1 = totalTokens p := by
  have h := totalTokens_set p i hi_lt (p[i] - 1)
  omega

/-- Legal moves in Version C on a list of pile sizes. -/
inductive Step : List Nat → List Nat → Prop where
  | one {p : List Nat} (i : Nat) (hi_lt : i < p.length) (hi : p[i] > 0) :
      Step p (p.set i (p[i] - 1))
  | two {p : List Nat} (i j : Nat) (hi_lt : i < p.length) (hj_lt : j < p.length)
      (hij : i ≠ j) (hi : p[i] > 0) (hj : p[j] > 0) :
      Step p ((p.set i (p[i] - 1)).set j (p[j] - 1))

theorem Step.length_eq {p q : List Nat} (h : Step p q) : q.length = p.length := by
  cases h <;> simp [List.length_set]

theorem Step.totalTokens_lt {p q : List Nat} (h : Step p q) :
    totalTokens q < totalTokens p := by
  cases h with
  | one i hi_lt hi =>
    have h1 := totalTokens_set_dec p i hi_lt hi
    omega
  | two i j hi_lt hj_lt hij hi hj =>
    have h1 := totalTokens_set p i hi_lt (p[i] - 1)
    have hj1 : j < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hj_lt
    have hp1j : (p.set i (p[i] - 1))[j] = p[j] :=
      List.getElem_set_ne hij hj1
    have h2 := totalTokens_set (p.set i (p[i] - 1)) j hj1 (p[j] - 1)
    omega

-- Normal-play impartial outcome classes (`Win` = N-position, `Lose` = P-position).
mutual
  inductive Win : List Nat → Prop where
    | step {p q : List Nat} : Step p q → Lose q → Win p

  inductive Lose : List Nat → Prop where
    | all {p : List Nat} : (∀ q, Step p q → Win q) → Lose p
end

theorem not_win_and_lose_of_tokens :
    ∀ (t : Nat) (p : List Nat), totalTokens p ≤ t → ¬ (Win p ∧ Lose p) := by
  intro t
  induction t with
  | zero =>
    intro p ht ⟨hw, hl⟩
    cases hw with
    | step hs _ =>
      have hlt := hs.totalTokens_lt
      omega
  | succ t ih =>
    intro p ht ⟨hw, hl⟩
    cases hw with
    | @step _ q hs hql =>
      cases hl with
      | all hall =>
        have hqw : Win q := hall q hs
        have hlt := hs.totalTokens_lt
        exact ih q (by omega) ⟨hqw, hql⟩

theorem not_win_and_lose (p : List Nat) : ¬ (Win p ∧ Lose p) :=
  not_win_and_lose_of_tokens (totalTokens p) p (Nat.le_refl _)

theorem win_or_lose_of_tokens :
    ∀ (t : Nat) (p : List Nat), totalTokens p ≤ t → Win p ∨ Lose p := by
  intro t
  induction t with
  | zero =>
    intro p ht
    right
    apply Lose.all
    intro q hs
    have hlt := hs.totalTokens_lt
    omega
  | succ t ih =>
    intro p ht
    by_cases hex : ∃ q, Step p q ∧ Lose q
    · rcases hex with ⟨q, hs, hl⟩
      exact Or.inl (Win.step hs hl)
    · right
      apply Lose.all
      intro q hs
      have hlt := hs.totalTokens_lt
      rcases ih q (by omega) with hqw | hql
      · exact hqw
      · exact False.elim (hex ⟨q, hs, hql⟩)

theorem win_or_lose (p : List Nat) : Win p ∨ Lose p :=
  win_or_lose_of_tokens (totalTokens p) p (Nat.le_refl _)

theorem win_iff_not_lose (p : List Nat) : Win p ↔ ¬ Lose p := by
  constructor
  · intro hw hl
    exact not_win_and_lose p ⟨hw, hl⟩
  · intro hnl
    rcases win_or_lose p with hw | hl
    · exact hw
    · exact False.elim (hnl hl)

theorem lose_iff_all_not_lose (p : List Nat) :
    Lose p ↔ ∀ q, Step p q → ¬ Lose q := by
  constructor
  · intro hl q hs hql
    have hw : Win q := by
      cases hl with
      | all hall => exact hall q hs
    exact not_win_and_lose q ⟨hw, hql⟩
  · intro hall
    apply Lose.all
    intro q hs
    exact (win_iff_not_lose q).2 (hall q hs)

/-- Lemma 1.1 of Danai-Ellis-Thanatipanonda: any all-even position is a P-position (`Lose`). -/
theorem allEven_lose_aux :
    ∀ (t : Nat) (p : List Nat), totalTokens p ≤ t → (∀ x ∈ p, x % 2 = 0) → Lose p := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro p ht heven
    apply Lose.all
    intro q hs
    cases hs with
    | one i hi_lt hi =>
      let q := p.set i (p[i] - 1)
      have hqi_lt : i < q.length := by simp [q, List.length_set]; exact hi_lt
      have hqi_val : q[i] = p[i] - 1 := List.getElem_set_self hqi_lt
      have hq_pos : q[i] > 0 := by
        rw [hqi_val]
        have := heven p[i] (List.getElem_mem hi_lt)
        omega
      let r := q.set i (q[i] - 1)
      have hstep2 : Step q r := Step.one i hqi_lt hq_pos
      have hr_even : ∀ x ∈ r, x % 2 = 0 := by
        intro x hx
        rcases List.mem_iff_getElem.1 hx with ⟨k, hk, hkx⟩
        rw [← hkx]
        by_cases hik : i = k
        · subst hik
          have hri_lt : i < r.length := hk
          have hr_self : r[i] = q[i] - 1 := List.getElem_set_self hri_lt
          rw [hr_self, hqi_val]
          have := heven p[i] (List.getElem_mem hi_lt)
          omega
        · have hk1 : k < q.length := by simpa [r, List.length_set] using hk
          have hk0 : k < p.length := by simpa [q, List.length_set] using hk1
          have hr1 : r[k] = q[k] := List.getElem_set_ne hik hk
          have hq1 : q[k] = p[k] := List.getElem_set_ne hik hk1
          rw [hr1, hq1]
          exact heven p[k] (List.getElem_mem hk0)
      have hrt : totalTokens r < totalTokens p := by
        have hlt1 : totalTokens q < totalTokens p := (Step.one i hi_lt hi).totalTokens_lt
        have hlt2 : totalTokens r < totalTokens q := hstep2.totalTokens_lt
        omega
      have hr_lose : Lose r := ih (totalTokens r) (by omega) r (Nat.le_refl _) hr_even
      exact Win.step hstep2 hr_lose
    | two i j hi_lt hj_lt hij hi hj =>
      let q := (p.set i (p[i] - 1)).set j (p[j] - 1)
      have hqi_lt : i < q.length := by simp [q, List.length_set]; exact hi_lt
      have hqj_lt : j < q.length := by simp [q, List.length_set]; exact hj_lt
      have hqi_val : q[i] = p[i] - 1 := by
        have hi1 : i < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hi_lt
        calc q[i] = (p.set i (p[i] - 1))[i]'hi1 :=
              List.getElem_set_ne (fun h => hij h.symm) hqi_lt
          _ = p[i] - 1 := List.getElem_set_self hi1
      have hqj_val : q[j] = p[j] - 1 :=
        List.getElem_set_self hqj_lt
      have hqi_pos : q[i] > 0 := by
        rw [hqi_val]
        have := heven p[i] (List.getElem_mem hi_lt)
        omega
      have hqj_pos : q[j] > 0 := by
        rw [hqj_val]
        have := heven p[j] (List.getElem_mem hj_lt)
        omega
      let r := (q.set i (q[i] - 1)).set j (q[j] - 1)
      have hstep2 : Step q r := Step.two i j hqi_lt hqj_lt hij hqi_pos hqj_pos
      have hr_even : ∀ x ∈ r, x % 2 = 0 := by
        intro x hx
        rcases List.mem_iff_getElem.1 hx with ⟨k, hk, hkx⟩
        rw [← hkx]
        by_cases hjk : j = k
        · subst hjk
          have hrj_self : r[j] = q[j] - 1 :=
            List.getElem_set_self hk
          rw [hrj_self, hqj_val]
          have := heven p[j] (List.getElem_mem hj_lt)
          omega
        · have hk2 : k < (q.set i (q[i] - 1)).length := by simpa [r, List.length_set] using hk
          have hr1 : r[k] = (q.set i (q[i] - 1))[k] :=
            List.getElem_set_ne hjk hk
          rw [hr1]
          by_cases hik : i = k
          · subst hik
            have hqi_self : (q.set i (q[i] - 1))[i] = q[i] - 1 :=
              List.getElem_set_self hk2
            rw [hqi_self, hqi_val]
            have := heven p[i] (List.getElem_mem hi_lt)
            omega
          · have hk1 : k < q.length := by simpa [List.length_set] using hk2
            have hk0 : k < p.length := by simpa [q, List.length_set] using hk1
            have hq2 : (q.set i (q[i] - 1))[k] = q[k] :=
              List.getElem_set_ne hik hk2
            have hk_p1 : k < (p.set i (p[i] - 1)).length := by simp [List.length_set]; exact hk0
            have hq1 : q[k] = (p.set i (p[i] - 1))[k]'hk_p1 :=
              List.getElem_set_ne hjk hk1
            have hq0 : (p.set i (p[i] - 1))[k]'hk_p1 = p[k] :=
              List.getElem_set_ne hik hk_p1
            rw [hq2, hq1, hq0]
            exact heven p[k] (List.getElem_mem hk0)
      have hrt : totalTokens r < totalTokens p := by
        have hlt1 : totalTokens q < totalTokens p := (Step.two i j hi_lt hj_lt hij hi hj).totalTokens_lt
        have hlt2 : totalTokens r < totalTokens q := hstep2.totalTokens_lt
        omega
      have hr_lose : Lose r := ih (totalTokens r) (by omega) r (Nat.le_refl _) hr_even
      exact Win.step hstep2 hr_lose

theorem allEven_lose (p : List Nat) (heven : ∀ x ∈ p, x % 2 = 0) : Lose p :=
  allEven_lose_aux (totalTokens p) p (Nat.le_refl _) heven

/-- Substantive admissibility for Conjecture 3.1 (`n ≥ 3`; the authors list
    the `n = 2` counterexamples `(2,2)` and `(2,5)` in Lemma 3.3). -/
def IsConjecture3_1Pos (n : Nat) (p : List Nat) : Prop :=
  3 ≤ n ∧
  (∀ x ∈ p, x ≤ n) ∧
  (∀ k, 1 ≤ k → k ≤ n → 2 ≤ p.count k) ∧
  ¬ (n = 3 ∧ p.count 1 = 2 ∧ p.count 2 = 2 ∧ p.count 3 = 3)

/-- Conjecture 3.1 of Danai-Ellis-Thanatipanonda (2026) for `n ≥ 3`. -/
def Conjecture3_1 : Prop :=
  ∀ n p, IsConjecture3_1Pos n p → (Lose p ↔ totalTokens p % 3 = 0)

/-- Literal printed statement of Conjecture 3.1 (including `n = 1, 2`). -/
def Conjecture3_1_literal : Prop :=
  ∀ n p, 1 ≤ n → (∀ x ∈ p, x ≤ n) →
    (∀ k, 1 ≤ k → k ≤ n → 2 ≤ p.count k) →
    ¬ (n = 3 ∧ p.count 1 = 2 ∧ p.count 2 = 2 ∧ p.count 3 = 3) →
    (Lose p ↔ totalTokens p % 3 = 0)

end OOOOOOB
