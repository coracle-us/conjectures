/-
Adapted from Lucas.lean, sum_prod_cycleSets_add.
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for transition systems.
-/
import AlonTarsiOrders.Lucas

/-! # Splitting weighted cycles of a transition system -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {β V : Type} [Fintype β] [DecidableEq β] [DecidableEq V]

def induced (G : Multidigraph V β) (P : β → Prop) : Multidigraph V (Subtype P) :=
  ⟨fun e => G.tail e.val,fun e => G.head e.val⟩

theorem sum_routes {R : Type*} [CommSemiring R] (H : Multidigraph V β) (F G : Finset β → R) :
    ∑ σ ∈ H.transitionSystems, ∏ C ∈ cycleSets σ, (F C + G C) =
      ∑ T : Finset β,
        (∑ σ ∈ (induced H (· ∈ T)).transitionSystems, ∏ C ∈ cycleSets σ, F (C.map (Function.Embedding.subtype _))) *
        (∑ σ ∈ (induced H (· ∉ T)).transitionSystems, ∏ C ∈ cycleSets σ, G (C.map (Function.Embedding.subtype _))) := by
  -- the sets stabilised by `σ`
  let Stab : Perm β → Finset β → Prop := fun σ T => ∀ x, σ x ∈ T ↔ x ∈ T
  have hmemC : ∀ σ : Perm β, ∀ C ∈ cycleSets σ, ∀ x, σ x ∈ C ↔ x ∈ C := by
    intro σ C hC x
    obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
    simp only [mem_cycleSet]
    exact Perm.sameCycle_apply_right
  -- step (a): expand each product
  have ha : ∀ σ : Perm β, ∏ C ∈ cycleSets σ, (F C + G C) =
      ∑ T ∈ univ.filter (Stab σ), (∏ C ∈ cycleSets σ with C ⊆ T, F C) *
        ∏ C ∈ cycleSets σ with ¬C ⊆ T, G C := by
    intro σ
    rw [prod_add]
    have hj : ∀ A ∈ (cycleSets σ).powerset,
        (cycleSets σ).filter (· ⊆ A.biUnion id) = A := by
      intro A hA
      rw [mem_powerset] at hA
      ext C
      simp only [mem_filter]
      constructor
      · rintro ⟨hC, hCA⟩
        obtain ⟨x, hx⟩ := nonempty_of_mem_cycleSets hC
        obtain ⟨D, hDA, hxD⟩ := mem_biUnion.1 (hCA hx)
        rwa [eq_cycleSet_of_mem hC hx, ← eq_cycleSet_of_mem (hA hDA) hxD]
      · intro hCA
        exact ⟨hA hCA, subset_biUnion_of_mem id hCA⟩
    refine sum_nbij' (fun A => A.biUnion id) (fun T => (cycleSets σ).filter (· ⊆ T)) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_powerset] at hA
      refine mem_filter.2 ⟨mem_univ _, fun x => ?_⟩
      simp only [mem_biUnion, id]
      exact exists_congr fun C => and_congr_right fun hC => hmemC σ C (hA hC) x
    · intro T _
      exact mem_powerset.2 (filter_subset _ _)
    · intro A hA
      exact hj A hA
    · intro T hT
      rw [mem_filter] at hT
      ext x
      simp only [mem_biUnion, mem_filter, id]
      constructor
      · rintro ⟨C, ⟨_, hCT⟩, hxC⟩
        exact hCT hxC
      · intro hx
        refine ⟨cycleSet σ x, ⟨cycleSet_mem_cycleSets σ x, fun y hy => ?_⟩, self_mem_cycleSet σ x⟩
        exact (iff_of_sameCycle hT.2 (mem_cycleSet.1 hy)).1 hx
    · intro A hA
      rw [hj A hA, filter_not, hj A hA]
  simp_rw [ha]
  rw [sum_comm' (t' := univ) (s' := fun T => H.transitionSystems.filter fun σ => Stab σ T)
    (h := fun σ T => by simp)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul_sum, ← sum_product']
  -- step (c): split a permutation stabilising `T`
  have hT' : ∀ σ : Perm β, Stab σ T → ∀ x, σ x ∉ T ↔ x ∉ T := fun σ h x => not_congr (h x)
  refine sum_bij' (fun σ hσ => (σ.subtypePerm (mem_filter.1 hσ).2,
      σ.subtypePerm (hT' σ (mem_filter.1 hσ).2)))
    (fun q _ => Perm.subtypeCongr q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    have h := (mem_transitionSystems H).mp (mem_filter.mp hσ).1
    refine mem_product.mpr ⟨(mem_transitionSystems _).mpr ?_, (mem_transitionSystems _).mpr ?_⟩
    · exact fun e => h e.val
    · exact fun e => h e.val
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_product.mp hq
    rw [mem_transitionSystems] at ha hb
    refine mem_filter.2 ⟨?_, fun x => ?_⟩
    · rw [mem_transitionSystems]
      intro e
      by_cases he : e ∈ T
      · rw [Perm.subtypeCongr.left_apply _ _ he]; exact ha ⟨e,he⟩
      · rw [Perm.subtypeCongr.right_apply _ _ he]; exact hb ⟨e,he⟩
    by_cases hx : x ∈ T
    · rw [Perm.subtypeCongr.left_apply _ _ hx]
      simp [hx]
    · rw [Perm.subtypeCongr.right_apply _ _ hx]
      simp only [hx, iff_false]
      exact (q.2 ⟨x, hx⟩).2
  · intro σ _
    ext x
    by_cases hx : x ∈ T
    · rw [Perm.subtypeCongr.left_apply _ _ hx]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hx]; rfl
  · intro q _
    refine Prod.ext ?_ ?_
    · ext x
      simp [Perm.subtypeCongr.left_apply _ _ x.2]
    · ext x
      simp [Perm.subtypeCongr.right_apply _ _ x.2]
  · intro σ hσ
    have hS := (mem_filter.1 hσ).2
    have h1 : (cycleSets σ).filter (· ⊆ T) = (cycleSets σ).filter fun C => ∀ x ∈ C, x ∈ T :=
      filter_congr fun C _ => Iff.rfl
    have h2 : (cycleSets σ).filter (fun C => ¬C ⊆ T) =
        (cycleSets σ).filter fun C => ∀ x ∈ C, x ∉ T := by
      refine filter_congr fun C hC => ?_
      obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
      constructor
      · intro hsub x hx hxT
        exact hsub fun z hz => (iff_of_sameCycle hS
          ((mem_cycleSet.1 hx).symm.trans (mem_cycleSet.1 hz))).1 hxT
      · intro hall hsub
        exact hall y (self_mem_cycleSet σ y) (hsub (self_mem_cycleSet σ y))
    rw [h1, h2, ← image_cycleSets_subtypePerm hS, ← image_cycleSets_subtypePerm (hT' σ hS),
      prod_image fun C _ D _ h => map_injective _ h, prod_image fun C _ D _ h => map_injective _ h]
    congr! 3

end Trail
