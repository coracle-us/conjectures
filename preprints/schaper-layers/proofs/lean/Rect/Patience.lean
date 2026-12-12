/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Cost

/-!
# The two triangularities of a permutation

At a permutation σ take a longest decreasing subsequence of length k.
Shuffling its positions produces only lexicographically earlier permutations.
Partitioning the domain into k increasing subsequences gives a product of
symmetric groups whose nontrivial shuffles produce only later permutations.
-/

open Finset Equiv
noncomputable section
namespace Rect

variable {n k : ℕ}

def key (σ : Perm (Fin n)) := toLex (fun i => σ i)

lemma key_injective : Function.Injective (@key n) := by
  intro σ τ h
  exact Equiv.ext (congrFun (congrArg ofLex h))

lemma earlier_of_decreasing {σ τ : Perm (Fin n)}
    (hs : ∀ i, τ i ≠ i → i < τ i → σ (τ i) < σ i) (ht : τ ≠ 1) :
    key (σ * τ) < key σ := by
  classical
  let S := univ.filter fun i => τ i ≠ i
  have ne : S.Nonempty := by
    by_contra h
    apply ht
    apply Equiv.ext
    intro i
    change τ i = i
    by_contra hn
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  let i := S.min' ne
  have hi : τ i ≠ i := (mem_filter.mp (min'_mem S ne)).2
  have hl (j) (hj : j < i) : τ j = j := by
    by_contra hj'
    exact hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,hj'⟩))
  have hgt : i < τ i := lt_of_not_ge fun h =>
    hi (τ.injective (hl _ (lt_of_le_of_ne h hi)))
  exact ⟨i, fun j hj => congrArg σ (hl j hj), hs i hi hgt⟩

lemma colors_later {σ τ : Perm (Fin n)} {c : Fin n → Fin k}
    (hc : ∀ i j, i < j → c i = c j → σ i < σ j)
    (ht : ∀ i, c (σ.symm (τ i)) = c i) :
    key σ ≤ key τ := by
  by_contra! h
  obtain ⟨i,hi,hi'⟩ := (show ∃ i, (∀ j, j < i → τ j = σ j) ∧ τ i < σ i from h)
  let j := σ.symm (τ i)
  have he : σ j = τ i := σ.apply_symm_apply _
  rcases lt_trichotomy j i with hlt | heq | hgt
  · exact hlt.ne (τ.injective ((hi _ hlt).trans he))
  · rw [heq] at he
    exact hi'.ne he.symm
  · have H := hc i j hgt (ht i).symm
    exact H.not_ge (he.le.trans hi'.le)

def decreasing (σ : Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → σ j < σ i

lemma longest (σ : Perm (Fin n)) (hn : 0 < n) :
    ∃ (k : ℕ) (e : Fin k ↪ Fin n) (c : Fin n → Fin k), 0 < k ∧
      (∀ π : Perm (Fin k), π ≠ 1 → key (σ * π.viaEmbedding e) < key σ) ∧
      (∀ i j, i < j → c i = c j → σ i < σ j) := by
  classical
  let D := (univ : Finset (Fin n)).powerset.filter (decreasing σ)
  have mem (s : Finset (Fin n)) : s ∈ D ↔ decreasing σ s := by simp [D]
  have dne : D.Nonempty := ⟨∅,(mem _).mpr (by simp [decreasing])⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image D card dne
  have hD := (mem S).mp hS
  let k := S.card
  let e : Fin k ↪ Fin n := S.orderEmbOfFin rfl |>.toEmbedding
  have he (i : Fin k) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  let subs := fun i : Fin n => D.filter fun s => ∀ j ∈ s, j < i ∧ σ i < σ j
  have sn (i) : (subs i).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨(mem _).mpr (by simp [decreasing]),by simp⟩⟩
  choose a ha hb using fun i => exists_max_image (subs i) card (sn i)
  have ins (i) : insert i (a i) ∈ D ∧ (insert i (a i)).card = (a i).card + 1 := by
    obtain ⟨hd,hs⟩ := mem_filter.mp (ha i)
    have hx : i ∉ a i := fun h => (hs i h).1.false
    refine ⟨(mem _).mpr ?_,card_insert_of_notMem hx⟩
    intro j hj l hl h
    rcases mem_insert.mp hj with rfl | hj
    · rcases mem_insert.mp hl with rfl | hl
      · exact (lt_irrefl _ h).elim
      · exact (h.asymm (hs l hl).1).elim
    · rcases mem_insert.mp hl with rfl | hl
      · exact (hs j hj).2
      · exact (mem _).mp hd j hj l hl h
  have lt (i) : (a i).card < k := by
    have H := hmax _ (ins i).1
    rw [(ins i).2] at H
    exact H
  let c : Fin n → Fin k := fun i => ⟨_,lt i⟩
  refine ⟨k,e,c,lt_of_le_of_lt (Nat.zero_le _) (lt ⟨0,hn⟩),?_,?_⟩
  · intro π hπ
    refine earlier_of_decreasing (fun i hi hi' => ?_) ?_
    · have hh : i ∈ Set.range e := by
        by_contra hne
        exact hi (π.viaEmbedding_apply_of_notMem e _ hne)
      obtain ⟨l,rfl⟩ := hh
      rw [Perm.viaEmbedding_apply] at hi' ⊢
      exact hD _ (he _) _ (he _) hi'
    · intro h
      exact hπ (Perm.viaEmbeddingHom_injective e (h.trans (map_one _).symm))
  · intro i j hij heq
    by_contra! hle
    have hji := lt_of_le_of_ne hle (fun h => hij.ne (σ.injective h.symm))
    have hmem : insert i (a i) ∈ subs j := by
      refine mem_filter.mpr ⟨(ins i).1,?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact ⟨hij,hji⟩
      · have H := (mem_filter.mp (ha i)).2 l hl
        exact ⟨H.1.trans hij,hji.trans H.2⟩
    have H := hb j _ hmem
    rw [(ins i).2] at H
    have eq : (a i).card = (a j).card := congrArg Fin.val heq
    omega

end Rect
end
