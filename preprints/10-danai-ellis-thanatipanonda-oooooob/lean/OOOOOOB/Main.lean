import OOOOOOB.CertH1
import OOOOOOB.CertG2

/-!
# Main Disproof of Danai–Ellis–Thanatipanonda Conjecture 3.1

Exports kernel-verified Lean 4.33.1 proofs (zero Mathlib, zero gaps,
kernel reduction only) refuting both directions of Conjecture 3.1 at `n = 7`:
- Forward disproof (`G1`, 63 tokens ≡ 0 mod 3, N-position via winning move to `H1`)
- Reverse disproof (`G2`, 70 tokens ≡ 1 mod 3, P-position)
- Literal `n = 2` boundary omissions (`G0a` 6 tokens and `G0b` 12 tokens)
-/

namespace OOOOOOB

def G1 : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7]
def G0a : List Nat := [1, 1, 2, 2]
def G0b : List Nat := [1, 1, 2, 2, 2, 2, 2]

theorem step_G1_H1 : Step G1 H1 :=
  Step.two 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem win_G1 : Win G1 :=
  Win.step step_G1_H1 lose_H1

theorem not_lose_G1 : ¬ Lose G1 :=
  fun hl => not_win_and_lose G1 ⟨win_G1, hl⟩

theorem G1_valid : IsConjecture3_1Pos 7 G1 := by
  refine ⟨by omega, by decide, ?_, by omega⟩
  intro k hk1 hk7
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    h | h | h | h | h | h | h <;> subst h <;> decide

theorem G1_mod3 : totalTokens G1 % 3 = 0 := rfl

theorem disproof_conjecture_3_1_forward : ¬ (Lose G1 ↔ totalTokens G1 % 3 = 0) :=
  fun h => not_lose_G1 (h.2 G1_mod3)

theorem G2_valid : IsConjecture3_1Pos 7 G2 := by
  refine ⟨by omega, by decide, ?_, by omega⟩
  intro k hk1 hk7
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    h | h | h | h | h | h | h <;> subst h <;> decide

theorem G2_mod3 : totalTokens G2 % 3 = 1 := rfl

theorem disproof_conjecture_3_1_reverse : ¬ (Lose G2 ↔ totalTokens G2 % 3 = 0) := by
  intro h
  have h0 : totalTokens G2 % 3 = 0 := h.1 lose_G2
  have h1 : totalTokens G2 % 3 = 1 := G2_mod3
  omega

theorem disproof_conjecture_3_1 : ¬ Conjecture3_1 :=
  fun h => disproof_conjecture_3_1_forward (h 7 G1 G1_valid)

theorem disproof_conjecture_3_1_literal : ¬ Conjecture3_1_literal :=
  fun h => disproof_conjecture_3_1_forward
    (h 7 G1 (by omega) G1_valid.2.1 G1_valid.2.2.1 G1_valid.2.2.2)

theorem win_G0a : Win G0a := by
  let H0a : List Nat := [0, 0, 2, 2]
  have hs : Step G0a H0a :=
    Step.two 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl : Lose H0a := by
    apply allEven_lose
    intro x hx
    simp only [H0a, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  exact Win.step hs hl

theorem win_G0b : Win G0b := by
  let H0b : List Nat := [0, 0, 2, 2, 2, 2, 2]
  have hs : Step G0b H0b :=
    Step.two 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl : Lose H0b := by
    apply allEven_lose
    intro x hx
    simp only [H0b, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact Win.step hs hl

end OOOOOOB
