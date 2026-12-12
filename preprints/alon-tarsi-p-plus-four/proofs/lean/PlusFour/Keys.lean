import PlusFour.Parts

/-!
# Separating the free odd variables from the fixed tokens

Only the order on the free odd blocks matters after this step.
-/

set_option autoImplicit false
namespace PlusFour
open Finset AlonTarsiOrders
variable {N : ℕ}

def marked (τ : Part) : Block := τ.part star
def hasFlag (τ : Part) : Bool := decide (Odd #(marked τ))
def oddFree (D : Block) : Bool := decide (star ∉ D ∧ Odd #D)
def rowOdd (τ : Part) : List ℕ :=
  ((partBlocks ord τ).filter oddFree).map ord.idx

def oddWord (τ : Fin N → Part) : List ℕ := pack fun i => rowOdd (τ i)

def keyOpt (D : Block) : Option ℕ := if star ∈ D then none else some (ord.idx D)

def checkLocal (τ : Part) : Bool :=
  decide (((oddPart (partBlocks ord τ)).map keyOpt =
    (if hasFlag τ then [none] else []) ++ (rowOdd τ).map some) ∧
    ((hasFlag τ).toNat + (rowOdd τ).length) % 2 = 1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma checkLocal_all : partsList.all checkLocal = true := by decide +kernel

lemma local_properties (τ : Part) :
    (oddPart (partBlocks ord τ)).map keyOpt =
      (if hasFlag τ then [none] else []) ++ (rowOdd τ).map some ∧
    ((hasFlag τ).toNat + (rowOdd τ).length) % 2 = 1 :=
  of_decide_eq_true (List.all_eq_true.mp checkLocal_all τ (partsList_complete τ))

lemma row_keyed (v : Fin N) (τ : Part) :
    ((((partBlocks ord τ).map (Prod.mk v)).filter fun t => decide (Odd #t.2)).map
      (tokKey star ord)) =
      flag (hasFlag τ) (N-1-v.val) ++ (rowOdd τ).map (N+·) := by
  let collapse : Option ℕ → ℕ := fun z => (z.map (N+·)).getD (N-1-v.val)
  have hh := congrArg (List.map collapse) (local_properties τ).1
  rw [List.map_append, List.map_map, List.map_map] at hh
  rw [List.filter_map, List.map_map]
  refine Eq.trans ?_ (hh.trans ?_)
  · apply List.map_congr_left
    intro D _
    by_cases h : star ∈ D <;> simp [keyOpt, collapse, tokKey, h]
  · cases hasFlag τ <;> rfl

theorem keys_eq (τ : Fin N → Part) :
    oddKeys star ord τ = keyed N (fun v => hasFlag (τ v)) (fun v => rowOdd (τ v)) := by
  simp only [oddKeys, tokens, List.filter_flatten, List.map_flatten, List.map_ofFn,
    keyed, pack, Function.comp_def, row_keyed]

lemma agree_iff (τ σ : Part) :
    agree star τ σ ↔ marked τ = marked σ := by
  constructor
  · intro h
    exact (σ.part_eq_of_mem
      ((h (marked τ) (τ.mem_part (mem_univ star))).mp (τ.part_mem.mpr (mem_univ _)))
      (τ.mem_part (mem_univ star))).symm
  · intro h D ha
    constructor
    · intro ht
      rw [← τ.part_eq_of_mem ht ha, show τ.part star = σ.part star from h]
      exact σ.part_mem.mpr (mem_univ _)
    · intro hs
      rw [← σ.part_eq_of_mem hs ha, ← show τ.part star = σ.part star from h]
      exact τ.part_mem.mpr (mem_univ _)

lemma reorder_pair (τ σ : Fin N → Part) (ha : ∀ v, agree star (τ v) (σ v)) :
    reorder star ord τ * reorder star ord σ =
      (∏ v, shuffleSign ord (τ v) * shuffleSign ord (σ v)) *
      ((-1:ℤ)^invCount (oddWord τ) * (-1:ℤ)^invCount (oddWord σ)) := by
  have he : (fun v => hasFlag (σ v)) = fun v => hasFlag (τ v) := by
    funext v
    simp only [hasFlag, (agree_iff _ _).mp (ha v)]
  have hp := paired_parity N (le_refl N) (fun v => hasFlag (τ v))
    (fun v => rowOdd (τ v)) (fun v => rowOdd (σ v)) (fun v => by
      have f := (local_properties (τ v)).2
      have g := (local_properties (σ v)).2
      rw [show hasFlag (σ v) = hasFlag (τ v) from congrFun he v] at g
      omega)
  rw [reorder, reorder, keys_eq, keys_eq, he, mul_mul_mul_comm, ← prod_mul_distrib,
    ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, hp, ← neg_one_pow_eq_pow_mod_two]
  rfl

lemma oddWord_eq (τ : Fin N → Part) :
    oddWord τ = ((flatBlocks ord τ).filter oddFree).map ord.idx := by
  simp only [oddWord, pack, rowOdd, flatBlocks, List.filter_flatten, List.map_flatten,
    List.map_ofFn, Function.comp_def]

theorem oddWord_count (τ : Fin N → Part) (D : Block) (ha : star ∉ D) (ho : Odd #D) :
    (oddWord τ).count (ord.idx D) = rowCount τ D := by
  rw [oddWord_eq, List.count_map_of_injective _ _ ord.idx_injective, List.count_filter,
      count_flatBlocks]
  simp [oddFree, ha, ho]

theorem good_iff (τ : Fin N → Part) :
    Good star τ ↔ (oddWord τ).Nodup := by
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h i
    by_cases hi : i ∈ oddWord τ
    · rw [oddWord_eq] at hi
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hi
      have hd : star ∉ D ∧ Odd #D := of_decide_eq_true (List.mem_filter.mp hD).2
      rw [oddWord_count τ D hd.1 hd.2]
      exact h D hd.1 hd.2
    · simp [List.count_eq_zero.mpr hi]
  · intro h D ha ho
    rw [← oddWord_count τ D ha ho]
    exact h _

end PlusFour
