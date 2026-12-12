/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import PlusFour.Bridge

/-!
# Token signs with one fixed permutation

This file adapts the sign and cancellation arguments in Nils Juenemann's
`AlonTarsiOrders/PairingTokens.lean` (Apache 2.0). Changes in this version
allow a fixed label. Odd tokens carrying that label cannot be exchanged,
so they get a separate ordered key for every row.
-/

set_option autoImplicit false
namespace PlusFour

open Finset Equiv AlonTarsiOrders WeightedPermanent
open scoped Nat
variable {q N : ℕ}

def Good (a : Fin q) (τ : Fin N → SetPartition q) : Prop :=
  ∀ B, a ∉ B → Odd #B → rowCount τ B ≤ 1

open Classical in
noncomputable def signedFibre (a : Fin q) (τ : Fin N → SetPartition q) : ℤ :=
  ∑ π : Fin q → Perm (Fin N), if CompatTuple τ π ∧ π a = 1 then ∏ i, sgnW (π i) else 0

lemma cancel_bad (a : Fin q) (τ : Fin N → SetPartition q) (h : ¬ Good a τ) :
    signedFibre a τ = 0 := by
  unfold Good at h
  push Not at h
  obtain ⟨B, ha, hBodd, hB⟩ := h
  obtain ⟨v₁, hv₁', v₂, hv₂', hne⟩ := Finset.one_lt_card.mp hB
  have hv₁ := (mem_filter.mp hv₁').2
  have hv₂ := (mem_filter.mp hv₂').2
  -- the involution: swap the values of rows `v₁` and `v₂` in every `π_i` with `i ∈ B`
  let f : (Fin q → Perm (Fin N)) → (Fin q → Perm (Fin N)) :=
    fun π i => if i ∈ B then π i * swap v₁ v₂ else π i
  have hff : ∀ π, f (f π) = π := by
    intro π; funext i
    simp only [f]
    split_ifs <;> simp [mul_assoc]
  have hcompat : ∀ π, CompatTuple τ π → CompatTuple τ (f π) := by
    intro π hπ v C hC i hi j hj
    simp only [f]
    by_cases hv : v = v₁ ∨ v = v₂
    · have hBv : B ∈ (τ v).parts := by rcases hv with rfl | rfl <;> assumption
      have hij : i ∈ B ↔ j ∈ B := by
        constructor <;> intro hm
        · rw [(τ v).eq_of_mem_parts hBv hC hm hi]; exact hj
        · rw [(τ v).eq_of_mem_parts hBv hC hm hj]; exact hi
      by_cases hiB : i ∈ B
      · have hjB := hij.1 hiB
        rw [ite_eq_left hiB, ite_eq_left hjB, Perm.mul_apply, Perm.mul_apply]
        have hBw : B ∈ (τ (swap v₁ v₂ v)).parts := by
          rcases hv with rfl | rfl
          · rw [swap_apply_left]; exact hv₂
          · rw [swap_apply_right]; exact hv₁
        exact hπ _ B hBw i hiB j hjB
      · rw [ite_eq_right hiB, ite_eq_right (fun h => hiB (hij.2 h))]
        exact hπ v C hC i hi j hj
    · have hfix : swap v₁ v₂ v = v := by
        rw [not_or] at hv
        exact swap_apply_of_ne_of_ne hv.1 hv.2
      have e : ∀ l, (if l ∈ B then π l * swap v₁ v₂ else π l) v = π l v := by
        intro l; split_ifs <;> simp [hfix]
      rw [e, e]
      exact hπ v C hC i hi j hj
  have hsign : ∀ π, ∏ i, sgnW (f π i) = -∏ i, sgnW (π i) := by
    intro π
    have : ∀ i, sgnW (f π i) = sgnW (π i) * if i ∈ B then -1 else 1 := by
      intro i
      simp only [f]
      split_ifs
      · simp [sgnW, Perm.sign_mul, Perm.sign_swap hne]
      · rw [mul_one]
    rw [prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const,
      hBodd.neg_one_pow]
    ring
  have hok : ∀ π, CompatTuple τ π ∧ π a = 1 → CompatTuple τ (f π) ∧ f π a = 1 := by
    intro π hπ
    exact ⟨hcompat _ hπ.1, by simp [f, ha, hπ.2]⟩
  unfold signedFibre
  refine sum_involution (fun π _ => f π) ?_ ?_ (fun _ _ => mem_univ _) (fun π _ => hff π)
  · intro π _
    by_cases hπ : CompatTuple τ π ∧ π a = 1
    · rw [ite_eq_left hπ, ite_eq_left (hok π hπ), hsign]; ring
    · rw [ite_eq_right hπ, ite_eq_right (fun h => hπ (hff π ▸ hok _ h)), add_zero]
  · intro π _ hF heq
    obtain ⟨i, hi⟩ := hBodd.pos.ne'.symm |> fun h => Finset.card_pos.1 hBodd.pos
    have := congrFun heq i
    simp only [f, ite_eq_left hi] at this
    have h1 := congrArg (fun g : Perm (Fin N) => g v₁) this
    simp only [Perm.mul_apply, swap_apply_left] at h1
    exact hne ((π i).injective h1).symm

def tokKey (a : Fin q) (O : BlockOrder q) (t : Fin N × Finset (Fin q)) : ℕ :=
  if a ∈ t.2 then N - 1 - t.1.val else N + O.idx t.2

def oddKeys (a : Fin q) (O : BlockOrder q) (τ : Fin N → SetPartition q) : List ℕ :=
  ((tokens O τ).filter fun t => decide (Odd #t.2)).map (tokKey a O)

lemma key_inj (a : Fin q) (O : BlockOrder q) (τ : Fin N → SetPartition q)
    (h : Good a τ) : (oddKeys a O τ).Nodup := by
  apply ((tokens_nodup O τ).filter _).map_on
  rintro ⟨v,B⟩ hv ⟨w,C⟩ hw he
  obtain ⟨hv,hodd⟩ := List.mem_filter.mp hv
  obtain ⟨hw,_⟩ := List.mem_filter.mp hw
  have hb : B ∈ (τ v).parts := (mem_tokens O).mp hv
  have hc : C ∈ (τ w).parts := (mem_tokens O).mp hw
  simp only [tokKey] at he
  split_ifs at he with hab hac hac
  · have hvw : v = w := Fin.ext (by omega)
    subst w
    exact Prod.ext rfl ((τ v).eq_of_mem_parts hb hc hab hac)
  · omega
  · omega
  · have heq : B = C := O.idx_injective (by omega)
    subst C
    have h1 := h B hab (of_decide_eq_true hodd)
    have hvw : v = w := by
      by_contra hne
      have hgt : 1 < rowCount τ B := Finset.one_lt_card.mpr
        ⟨v, mem_filter.mpr ⟨mem_univ _,hb⟩, w, mem_filter.mpr ⟨mem_univ _,hc⟩, hne⟩
      omega
    exact Prod.ext hvw rfl

theorem sign_frozen (a : Fin q) (O : BlockOrder q)
    {τ : Fin N → SetPartition q} {π : Fin q → Perm (Fin N)} {σ : Fin N → SetPartition q}
    (hπ : CompatTuple τ π) (hσ : Recv τ π σ) (ha : π a = 1) (hodd : Good a τ) :
    ∏ i, sgnW (π i) = (∏ v, shuffleSign O (τ v)) * (∏ c, shuffleSign O (σ c)) *
      ((-1:ℤ)^invCount (oddKeys a O τ) * (-1:ℤ)^invCount (oddKeys a O σ)) := by
  set R := (tokens O τ).flatMap tokenSeg
  set tok : Fin N × Finset (Fin q) → Fin N × Finset (Fin q) := fun t => (tokenCol π t, t.2)
  -- `Θ` maps the segment of each sent token onto the segment of the received token
  have hmap : R.map (cellPerm π) = ((tokens O τ).map tok).flatMap tokenSeg := by
    rw [List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun t ht => ?_)
    obtain ⟨v, B⟩ := t
    have hB := (mem_tokens O).1 ht
    simp only [tokenSeg, List.map_map, tok]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp_apply, cellPerm_apply, tokenCol_eq hπ hB ((mem_sort _).1 hi)]
  -- the received tokens are a rearrangement of the column tokens
  have hperm : ((tokens O τ).map tok).Perm (tokens O σ) := by
    refine (List.perm_ext_iff_of_nodup ?_ (tokens_nodup O σ)).2 fun t => ?_
    · refine (tokens_nodup O τ).map_on fun t ht t' ht' h => ?_
      obtain ⟨v, B⟩ := t
      obtain ⟨v', B'⟩ := t'
      simp only [tok, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have hB := (mem_tokens O).1 ht
      have hB' := (mem_tokens O).1 ht'
      obtain ⟨i, hi⟩ := (τ v).nonempty_of_mem_parts hB
      rw [tokenCol_eq hπ hB hi, tokenCol_eq hπ hB' hi] at h1
      exact Prod.ext ((π i).injective h1) rfl
    · obtain ⟨c, B⟩ := t
      rw [mem_tokens, List.mem_map]
      constructor
      · rintro ⟨⟨v, B'⟩, ht, he⟩
        simp only [tok, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hB := (mem_tokens O).1 ht
        exact (hσ _ _).2 ⟨v, hB, fun i hi => (tokenCol_eq hπ hB hi).symm⟩
      · intro hB
        obtain ⟨v, hv, hvc⟩ := (hσ c B).1 hB
        obtain ⟨i, hi⟩ := (τ v).nonempty_of_mem_parts hv
        exact ⟨(v, B), (mem_tokens O).2 hv, by simp [tok, tokenCol_eq hπ hv hi, hvc i hi]⟩
  have hk1 : ((((tokens O τ).map tok).filter fun t => decide (Odd #t.2)).map
      (tokKey a O)) = oddKeys a O τ := by
    rw [List.filter_map, List.map_map]
    apply List.map_congr_left
    rintro ⟨v,B⟩ hv
    have hb : B ∈ (τ v).parts := (mem_tokens O).mp (List.mem_filter.mp hv).1
    by_cases hab : a ∈ B
    · have ht : tokenCol π (v,B) = v := by rw [tokenCol_eq hπ hb hab, ha]; rfl
      simp only [Function.comp_apply, tok, tokKey, ht]
    · simp [Function.comp_apply, tok, tokKey, hab]
  have hnd : (((tokens O τ).map tok).flatMap tokenSeg).Nodup := by
    rw [← hmap]; exact (tokens_flatMap_seg_nodup O τ).map (cellPerm π).injective
  have hpar := invCount_flatMap_perm_parity tokenSeg (tokKey a O) (fun t => decide (Odd #t.2))
    (fun t => by simp [tokenSeg]) hperm hnd (by rw [hk1]; exact key_inj a O τ hodd)
  rw [hk1, ← hmap] at hpar
  have hΘ := neg_one_pow_invCount_map (tokens_flatMap_seg_nodup O τ) (tokens_flatMap_seg_length O τ) (cellPerm π)
  rw [sign_cellPerm, tokens_invCount] at hΘ
  have hsq : (∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v)) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun v _ => shuffleSign_sq O _
  have hpar' : (-1 : ℤ) ^ invCount (R.map (cellPerm π)) * (∏ c, shuffleSign O (σ c)) =
      (-1:ℤ)^invCount (oddKeys a O τ) * (-1:ℤ)^invCount (oddKeys a O σ) := by
    rw [← tokens_invCount O σ, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, hpar,
      ← neg_one_pow_eq_pow_mod_two]
    rfl
  calc ∏ i, sgnW (π i) = (∏ i, sgnW (π i)) * ((∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v))) := by
        rw [hsq, mul_one]
    _ = (∏ v, shuffleSign O (τ v)) * (-1 : ℤ) ^ invCount (R.map (cellPerm π)) := by rw [hΘ]; ring
    _ = _ := by
        rw [← hpar']
        have h1 : (∏ c, shuffleSign O (σ c)) * (∏ c, shuffleSign O (σ c)) = 1 := by
          rw [← prod_mul_distrib]; exact prod_eq_one fun v _ => shuffleSign_sq O _
        linear_combination (∏ v, shuffleSign O (τ v)) * (-1 : ℤ) ^ invCount (R.map (cellPerm π)) * h1.symm

end PlusFour
