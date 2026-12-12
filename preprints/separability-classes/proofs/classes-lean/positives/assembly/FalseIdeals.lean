import Slots

/-!
# Maximal false ideals and the common palette

A true ideal lies below no maximal false ideal. Conversely every false
ideal lies below one. The required number of colors is the largest
block count over the maximal partitions of the maximal false ideals.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset

variable {α : Type} {U : Set (Ideal α)}

scoped instance idealFinite [Finite α] : Finite (Ideal α) :=
  Finite.of_injective (fun H : Ideal α => (H.val : Set (Setoid α)))
    (fun _ _ h => Subtype.ext (LowerSet.ext h))

def maxFalse (U : Set (Ideal α)) : Set (Ideal α) := {H | Maximal (· ∉ U) H}

abbrev Bad (U : Set (Ideal α)) := {H // H ∈ maxFalse U}

def countFalse (U : Set (Ideal α)) := (maxFalse U).ncard

theorem false_proper (hu : IsLabel U) {H : Ideal α} (h : H ∉ U) : Proper H := by
  intro ht
  obtain ⟨L, hl⟩ := hu.1
  have hle : L.val ≤ H.val :=
    LowerSet.coe_subset_coe.mp fun _ _ => H.val.lower le_top ht
  exact h (hu.2 (show L ≤ H from hle) hl)

variable [Fintype α]

scoped instance badFintype (U : Set (Ideal α)) : Fintype (Bad U) := Fintype.ofFinite _

theorem bad_card (U : Set (Ideal α)) : Fintype.card (Bad U) = countFalse U := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq _

theorem bad_above {L : Ideal α} (hl : L ∉ U) : ∃ H : Bad U, L ≤ H.val := by
  obtain ⟨H, hh, hmax⟩ := Finite.exists_le_maximal (p := (· ∉ U)) hl
  exact ⟨⟨H, hmax⟩, hh⟩

theorem label_iff (hu : IsLabel U) (L : Ideal α) :
    L ∈ U ↔ ∀ H : Bad U, ¬ L ≤ H.val := by
  refine ⟨fun hl H hle => H.property.1 (hu.2 hle hl), fun h => ?_⟩
  by_contra hl
  obtain ⟨H, hh⟩ := bad_above hl
  exact h H hh

theorem count_zero_iff : countFalse U = 0 ↔ U = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro L
    by_contra hl
    obtain ⟨H, _⟩ := bad_above hl
    have hp := Fintype.card_pos_iff.mpr (show Nonempty (Bad U) from ⟨H⟩)
    rw [bad_card, h] at hp
    exact lt_irrefl 0 hp
  · rintro rfl
    have he : maxFalse (Set.univ : Set (Ideal α)) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h => h.1 (Set.mem_univ _))
    rw [countFalse, he, Set.ncard_empty]

abbrev Choice (U : Set (Ideal α)) := Σ H : Bad U, Peak H.val

def palette (U : Set (Ideal α)) : ℕ := univ.sup (fun p : Choice U => blocks p.2.val)

theorem palette_fits (H : Bad U) : Fits H.val (palette U) := by
  intro σ
  exact le_sup (f := fun p : Choice U => blocks p.2.val) (mem_univ ⟨H, σ⟩)

theorem bad_exists (h : 0 < countFalse U) : Nonempty (Bad U) := by
  rw [← bad_card] at h
  exact Fintype.card_pos_iff.mp h

theorem palette_attained (h : 0 < countFalse U) : ∃ H : Bad U, Tight H.val (palette U) := by
  obtain ⟨H⟩ := bad_exists h
  obtain ⟨σ⟩ := peak_exists H.val
  obtain ⟨⟨L, τ⟩, _, he⟩ := exists_mem_eq_sup univ
    (show (univ : Finset (Choice U)).Nonempty from ⟨⟨H, σ⟩, mem_univ _⟩)
    (fun p => blocks p.2.val)
  exact ⟨L, palette_fits L, τ, he.symm⟩

theorem blocks_le_sites (P : Setoid α) : blocks P ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk P) Quotient.mk_surjective

theorem palette_bounds (hu : IsLabel U) (h : 0 < countFalse U) :
    2 ≤ palette U ∧ palette U ≤ Fintype.card α := by
  obtain ⟨H⟩ := bad_exists h
  exact ⟨(palette_fits H).two (false_proper hu H.property.1),
    Finset.sup_le fun _ _ => blocks_le_sites _⟩

end
end PartitionClasses.Labels
