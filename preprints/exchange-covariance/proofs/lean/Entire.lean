import Amplify

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


namespace Pair
variable {α : Type*} [DecidableEq α] [Fintype α] {d : Pair α}

lemma rich_of_extra {A : Finset α} (hp : A ∈ d.P) (hq : A ∉ d.Q)
    (hb : d.Q.Nonempty) : d.Rich := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨⟨he,hf⟩,ha⟩ := memP.mp hp
  obtain ⟨⟨he',hf'⟩,hb⟩ := memQ.mp hB
  have hn : ¬ d.Base (insert d.f A) := fun h => hq (memQ.mpr ⟨⟨he,hf⟩,h⟩)
  have hne := d.ne
  have hne' := d.ne.symm
  constructor
  · obtain ⟨x,hx,hx',h⟩ := ha.into hb (mem_insert_self _ _) (by grind)
    by_cases hn' : d.e = x
    · subst x
      rw [erase_insert he] at h
      contradiction
    rw [erase_insert_of_ne hn',insert_comm] at h
    exact ⟨_,memI.mpr ⟨by unfold Clean; grind,h⟩⟩
  obtain ⟨y,hy,hy',h⟩ := ha.exchange hb (mem_insert_self _ _) (by grind)
  rw [erase_insert he] at h
  have : y ≠ d.f := by grind
  exact ⟨_,memS.mpr ⟨by unfold Clean; grind,h⟩⟩

lemma overlap_all (d : Pair α) :
    |Real.sqrt ((d.P.card:ℝ)*d.Q.card) - Real.sqrt ((d.I.card:ℝ)*d.S.card)| ≤ d.W.card := by
  by_cases h : d.Rich
  · exact (Sig.Model.of_pair h).both
  have hz : (d.I.card:ℝ)*d.S.card = 0 := by
    by_cases hi : d.I.Nonempty
    · have hs : ¬ d.S.Nonempty := fun hs => h ⟨hi,hs⟩
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,mul_zero]
    rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero,zero_mul]
  rw [hz,Real.sqrt_zero,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_empty_or_nonempty d.P with hp|hp
  · simp only [hp,card_empty,Nat.cast_zero,zero_mul,Real.sqrt_zero,Nat.cast_nonneg]
  rcases eq_empty_or_nonempty d.Q with hq|hq
  · simp only [hq,card_empty,Nat.cast_zero,mul_zero,Real.sqrt_zero,Nat.cast_nonneg]
  have he : d.P = d.Q := by
    ext A
    constructor
    · intro h1
      by_contra h2
      exact h (rich_of_extra h1 h2 hq)
    intro h1
    by_contra h2
    have hf : d.flip.Rich := rich_of_extra (A := A) (by rwa [flip_P]) (by rwa [flip_Q]) (by rwa [flip_Q])
    exact h hf.rev
  rw [W,he,inter_self,Real.sqrt_mul_self (by positivity)]

end Pair

end Corr

