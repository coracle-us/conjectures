import PlusFour.Frozen

/-!
# Matching free blocks with the distinguished permutation fixed

The matching of every block that carries the fixed label is forced.
For every other block we get the factorial of the number of its copies.
-/

set_option autoImplicit false
namespace PlusFour

open Finset Equiv AlonTarsiOrders WeightedPermanent
open scoped Nat

variable {q N : ℕ}

def agree (a : Fin q) (τ σ : SetPartition q) : Prop :=
  ∀ D, a ∈ D → (D ∈ τ.parts ↔ D ∈ σ.parts)

instance (a : Fin q) (τ σ : SetPartition q) : Decidable (agree a τ σ) := by
  unfold agree; infer_instance

def locked (a : Fin q) (τ σ : Fin N → SetPartition q)
    (D : Finset (Fin q)) (β : SendRows τ D ≃ SendRows σ D) : Prop :=
  a ∈ D → ∀ v, (β v).val = v.val

instance (a : Fin q) (τ σ : Fin N → SetPartition q)
    (D : Finset (Fin q)) : DecidablePred (locked a τ σ D) := by
  intro; unfold locked; infer_instance

lemma lock_iff (a : Fin q) (τ σ : Fin N → SetPartition q)
    (π : {π : Fin q → Perm (Fin N) // CompatTuple τ π ∧ Recv τ π σ}) :
    π.val a = 1 ↔ ∀ D, locked a τ σ D (recvEquiv τ σ π D) := by
  have he : ∀ D, a ∈ D → ∀ v : SendRows τ D,
      ((recvEquiv τ σ π D) v).val = π.val a v.val := by
    intro D ha v
    exact π.property.1 v.val D v.property _ (min'_mem _ _) a ha
  constructor
  · intro h D ha v
    rw [he D ha v, h]; rfl
  · intro h
    apply Equiv.ext
    intro v
    let D := (τ v).part a
    have hD : D ∈ (τ v).parts := (τ v).part_mem.mpr (mem_univ _)
    have ha : a ∈ D := (τ v).mem_part_self.mpr (mem_univ _)
    exact (he D ha ⟨v,hD⟩).symm.trans (h D ha ⟨v,hD⟩)

def lockedEquiv (a : Fin q) (τ σ : Fin N → SetPartition q) :
    {π : Fin q → Perm (Fin N) // (CompatTuple τ π ∧ Recv τ π σ) ∧ π a = 1} ≃
      ∀ D, {β : SendRows τ D ≃ SendRows σ D // locked a τ σ D β} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun π => CompatTuple τ π ∧ Recv τ π σ)
    (fun π => π a = 1)).symm.trans
  ((Equiv.subtypeEquiv (recvEquiv τ σ) (lock_iff a τ σ)).trans
    (Equiv.subtypePiEquivPi (p := locked a τ σ)))

lemma forced_unique (a : Fin q) (τ σ : Fin N → SetPartition q)
    (D : Finset (Fin q)) (ha : a ∈ D) (hh : ∀ v, D ∈ (τ v).parts ↔ D ∈ (σ v).parts) :
    Fintype.card {β : SendRows τ D ≃ SendRows σ D // locked a τ σ D β} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨Equiv.subtypeEquivRight hh, fun _ _ => rfl⟩, ?_⟩
  intro β
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Subtype.ext (β.property ha v)

lemma forced_agree (a : Fin q) (τ σ : Fin N → SetPartition q)
    (D : Finset (Fin q)) (ha : a ∈ D)
    (β : {β : SendRows τ D ≃ SendRows σ D // locked a τ σ D β}) (v : Fin N) :
    D ∈ (τ v).parts ↔ D ∈ (σ v).parts := by
  constructor
  · intro h
    have hw : (β.val ⟨v,h⟩).val = v := β.property ha ⟨v,h⟩
    exact hw ▸ (β.val ⟨v,h⟩).property
  · intro h
    let w := β.val.symm ⟨v,h⟩
    have he := β.property ha w
    have hw : w.val = v := by
      rw [← he]
      exact congrArg Subtype.val (β.val.apply_symm_apply ⟨v,h⟩)
    exact hw ▸ w.property

lemma free_card (a : Fin q) (τ σ : Fin N → SetPartition q)
    (D : Finset (Fin q)) (ha : a ∉ D) :
    Fintype.card {β : SendRows τ D ≃ SendRows σ D // locked a τ σ D β} =
      if rowCount τ D = rowCount σ D then (rowCount τ D)! else 0 := by
  have h1 : Fintype.card (SendRows τ D) = rowCount τ D := by rw [Fintype.card_subtype]; rfl
  have h2 : Fintype.card (SendRows σ D) = rowCount σ D := by rw [Fintype.card_subtype]; rfl
  have hh : ∀ β, locked a τ σ D β := fun _ hm => (ha hm).elim
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hh)]
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans (h.trans h2.symm))), h1]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e => h (h1.symm.trans ((Fintype.card_congr e).trans h2))⟩

def matchCount (a : Fin q) (τ σ : Fin N → SetPartition q) : ℕ :=
  ∏ D : Finset (Fin q) with a ∉ D,
    if rowCount τ D = rowCount σ D then (rowCount τ D)! else 0

theorem card_locked (a : Fin q) (τ σ : Fin N → SetPartition q) :
    #{π : Fin q → Perm (Fin N) | (CompatTuple τ π ∧ Recv τ π σ) ∧ π a = 1} =
      if ∀ v, agree a (τ v) (σ v) then matchCount a τ σ else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (lockedEquiv a τ σ)]
  split_ifs with h
  · rw [Fintype.card_pi, matchCount, prod_filter]
    refine prod_congr rfl fun D _ => ?_
    by_cases ha : a ∈ D
    · rw [ite_eq_right (not_not.mpr ha)]
      exact forced_unique a τ σ D ha (fun v => h v D ha)
    · rw [ite_eq_left ha]
      exact free_card a τ σ D ha
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun β => h (fun v D ha => forced_agree a τ σ D ha (β D) v)⟩

/-- All signs from collecting tokens in a row, with unique keys for fixed tokens. -/
def reorder (a : Fin q) (O : BlockOrder q) (τ : Fin N → SetPartition q) : ℤ :=
  (∏ v, shuffleSign O (τ v)) * (-1:ℤ)^invCount (oddKeys a O τ)

open Classical in
theorem fibre_formula (a : Fin q) (O : BlockOrder q) (τ : Fin N → SetPartition q) :
    signedFibre a τ = ∑ σ : Fin N → SetPartition q,
      if Good a τ ∧ ∀ v, agree a (τ v) (σ v) then
        reorder a O τ * reorder a O σ * (matchCount a τ σ : ℤ) else 0 := by
  by_cases hg : Good a τ
  · have hfib : signedFibre a τ = ∑ σ : Fin N → SetPartition q,
        ∑ π : Fin q → Perm (Fin N), if (CompatTuple τ π ∧ Recv τ π σ) ∧ π a = 1
          then ∏ i, sgnW (π i) else 0 := by
      rw [signedFibre, sum_comm]
      refine sum_congr rfl fun π _ => ?_
      by_cases hπ : CompatTuple τ π ∧ π a = 1
      · obtain ⟨σ₀, h₀, huniq⟩ := existsUnique_recv hπ.1
        rw [ite_eq_left hπ, sum_eq_single σ₀]
        · rw [ite_eq_left ⟨⟨hπ.1,h₀⟩,hπ.2⟩]
        · intro σ _ hσ
          rw [ite_eq_right (fun h => hσ (huniq σ h.1.2))]
        · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right hπ]
        exact (sum_eq_zero fun σ _ => ite_eq_right fun h => hπ ⟨h.1.1,h.2⟩).symm
    rw [hfib]
    refine sum_congr rfl fun σ _ => ?_
    have hterm : ∀ π : Fin q → Perm (Fin N),
        (if (CompatTuple τ π ∧ Recv τ π σ) ∧ π a = 1 then ∏ i, sgnW (π i) else 0) =
        reorder a O τ * reorder a O σ *
          (if (CompatTuple τ π ∧ Recv τ π σ) ∧ π a = 1 then (1:ℤ) else 0) := by
      intro π
      split_ifs with h
      · rw [sign_frozen a O h.1.1 h.1.2 h.2 hg, reorder, reorder]; ring
      · rw [mul_zero]
    simp only [hterm, ← mul_sum]
    rw [sum_boole, card_locked]
    by_cases h : ∀ v, agree a (τ v) (σ v) <;> simp [hg,h]
  · rw [cancel_bad a τ hg]
    simp [hg]

end PlusFour
