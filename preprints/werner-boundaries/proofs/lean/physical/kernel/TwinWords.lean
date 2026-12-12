import WBExterior
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Words with two excess copies

A coloring of all sites with n−2 labels can identify two independent
pairs or three sites in one class. The same construction handles both.
-/
noncomputable section
open Equiv Finset WBDispersion WBDispersion.Permutations
namespace WBBoundary.Kernel
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
  {i j a b : α}

structure Twins (i j a b : α) : Prop where
  ij : i ≠ j
  ia : i ≠ a
  ib : i ≠ b
  ja : j ≠ a
  jb : j ≠ b

def label (i j a b k : α) := if k = i then a else if k = j then b else k

omit [Fintype α] in
theorem Twins.label_i (_t : Twins i j a b) : label i j a b i = a := by simp [label]
omit [Fintype α] in
theorem Twins.label_j (t : Twins i j a b) : label i j a b j = b := by simp [label,t.ij.symm]

omit [Fintype α] in
theorem label_other {k : α} (hi : k ≠ i) (hj : k ≠ j) : label i j a b k = k :=
  by simp [label,hi,hj]

theorem Twins.off (t : Twins i j a b) (k : α) :
    label i j a b k ∈ (univ.erase i).erase j := by
  simp only [mem_erase,mem_univ,and_true]
  unfold label
  split
  · exact ⟨t.ja.symm,t.ia.symm⟩
  split
  · exact ⟨t.jb.symm,t.ib.symm⟩
  exact ⟨by assumption,by assumption⟩

theorem Twins.coloring (t : Twins i j a b) (hd : Fintype.card α - 2 ≤ Fintype.card β) :
    ∃ w : Word α β, ∀ k l, w k = w l ↔ label i j a b k = label i j a b l := by
  have hn : Fintype.card ↥((univ.erase i).erase j) ≤ Fintype.card β := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_erase.mpr ⟨t.ij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ,Nat.sub_sub]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  exact ⟨fun k => e ⟨_,t.off k⟩,fun k l => e.injective.eq_iff.trans Subtype.ext_iff⟩

omit [Fintype α] in
theorem Twins.fiber_i (t : Twins i j a b) (k : α) :
    label i j a b k = label i j a b i ↔ k = i ∨ k = a ∨ (a = b ∧ k = j) := by
  rw [t.label_i]
  by_cases hi : k = i
  · simp [hi,label]
  by_cases hj : k = j
  · rw [hj,t.label_j]
    simp [t.ij.symm,t.ja,eq_comm]
  rw [label_other hi hj]
  simp [hi,hj]

omit [Fintype α] in
theorem Twins.fiber_j (t : Twins i j a b) {k : α} (hi : k ≠ i) :
    label i j a b k = label i j a b j ↔ k = j ∨ k = b := by
  rw [t.label_j]
  by_cases hj : k = j
  · rw [hj,t.label_j]; simp
  rw [label_other hi hj]
  simp [hj]

omit [Fintype α] in
theorem Twins.unique_off (_t : Twins i j a b) {k l : α} (hi : k ≠ i) (hj : k ≠ j)
    (hi' : l ≠ i) (hj' : l ≠ j) (he : label i j a b k = label i j a b l) :
    k = l := by rwa [label_other hi hj,label_other hi' hj'] at he

def preserves (w : Word α β) (τ : Perm α) : Prop := ∀ k, w (τ k) = w k

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem preserves.mul {w : Word α β} {σ τ : Perm α} (hσ : preserves w σ) (hτ : preserves w τ) :
    preserves w (σ*τ) := fun k => (hσ (τ k)).trans (hτ k)

omit [Fintype α] [Fintype β] in
theorem preserves.swap {w : Word α β} (he : w i = w j) : preserves w (Equiv.swap i j) :=
  fun k => (congrFun (swap_fixes he) k).symm

end WBBoundary.Kernel
