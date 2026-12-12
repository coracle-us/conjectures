import PlusFour.Parity

/-!
# Enumerating the 52 partitions on five symbols

Each block is represented by its least element. The code is an
idempotent map f on Fin 5 with f i ≤ i, hence there are only 120
candidates for the check of the list.
-/
set_option autoImplicit false
namespace PlusFour
open Finset AlonTarsiOrders

abbrev Block := Finset (Fin 5)
abbrev Code := Fin 2 × Fin 3 × Fin 4 × Fin 5

def readCode (c : Code) : Fin 5 → Fin 5 :=
  ![0, ⟨c.1.val, by omega⟩, ⟨c.2.1.val, by omega⟩, ⟨c.2.2.1.val, by omega⟩, c.2.2.2]

local instance decRead (c : Code) : DecidableRel (Setoid.ker (readCode c)).r := fun x y =>
  inferInstanceAs (Decidable (readCode c x = readCode c y))

def decode (c : Code) : Part :=
  Finpartition.ofSetoid (Setoid.ker (readCode c))

def validCode (c : Code) : Prop := ∀ i, readCode c (readCode c i) = readCode c i
instance (c : Code) : Decidable (validCode c) := by unfold validCode; infer_instance

def codes : List Code :=
  [(0,0,0,0), (0,0,0,4), (0,0,3,0), (0,0,3,3), (0,0,3,4), (0,2,0,0),
   (0,2,0,2), (0,2,0,4), (0,2,2,0), (0,2,2,2), (0,2,2,4), (0,2,3,0),
   (0,2,3,2), (0,2,3,3), (0,2,3,4), (1,0,0,0), (1,0,0,1), (1,0,0,4),
   (1,0,1,0), (1,0,1,1), (1,0,1,4), (1,0,3,0), (1,0,3,1), (1,0,3,3),
   (1,0,3,4), (1,1,0,0), (1,1,0,1), (1,1,0,4), (1,1,1,0), (1,1,1,1),
   (1,1,1,4), (1,1,3,0), (1,1,3,1), (1,1,3,3), (1,1,3,4), (1,2,0,0),
   (1,2,0,1), (1,2,0,2), (1,2,0,4), (1,2,1,0), (1,2,1,1), (1,2,1,2),
   (1,2,1,4), (1,2,2,0), (1,2,2,1), (1,2,2,2), (1,2,2,4), (1,2,3,0),
   (1,2,3,1), (1,2,3,2), (1,2,3,3), (1,2,3,4)]
def partsList : List Part := codes.map decode

def blockList : List Block :=
  [{1}, {0,1}, {1,2}, {0,1,2}, {1,3}, {0,1,3},
   {1,2,3}, {0,1,2,3}, {1,4}, {0,1,4}, {1,2,4}, {0,1,2,4},
   {1,3,4}, {0,1,3,4}, {1,2,3,4}, {0,1,2,3,4}, {0}, {2},
   {3}, {0,2,3}, {4}, {0,2,4}, {0,3,4}, {2,3,4},
   {0,2}, {3,4}, {0,3}, {2,4}, {0,4}, {2,3},
   {0,2,3,4}, {}]

set_option maxRecDepth 8000 in
def ord : BlockOrder 5 where
  list := blockList
  nodup := by decide +kernel
  complete := by decide +kernel

def first (τ : Part) (i : Fin 5) : Fin 5 :=
  (τ.part i).min' (τ.part_nonempty.mpr (mem_univ _))

lemma first_mem (τ : Part) (i : Fin 5) : first τ i ∈ τ.part i :=
  Finset.min'_mem _ _

lemma first_le (τ : Part) (i : Fin 5) : first τ i ≤ i :=
  Finset.min'_le _ _ (τ.mem_part (mem_univ _))

lemma first_eq_iff (τ : Part) (i j : Fin 5) :
    first τ i = first τ j ↔ τ.part i = τ.part j := by
  constructor
  · intro h
    exact τ.eq_of_mem_parts (τ.part_mem.mpr (mem_univ _)) (τ.part_mem.mpr (mem_univ _))
      (first_mem τ i) (h.symm ▸ first_mem τ j)
  · intro h
    unfold first
    simp only [h]

def encode (τ : Part) : Code :=
  (⟨(first τ 1).val, by have h := first_le τ 1; omega⟩,
   ⟨(first τ 2).val, by have h := first_le τ 2; omega⟩,
   ⟨(first τ 3).val, by have h := first_le τ 3; omega⟩,
   first τ 4)

lemma encode_read (τ : Part) : readCode (encode τ) = first τ := by
  funext i
  fin_cases i
  · have h := first_le τ 0
    change 0 = first τ 0
    omega
  all_goals rfl

lemma encode_valid (τ : Part) : validCode (encode τ) := by
  intro i
  rw [encode_read, first_eq_iff]
  exact τ.part_eq_of_mem (τ.part_mem.mpr (mem_univ _)) (first_mem τ i)

lemma decode_encode (τ : Part) : decode (encode τ) = τ := by
  have he : ∀ i, (decode (encode τ)).part i = τ.part i := by
    intro i
    ext j
    rw [decode, Finpartition.mem_part_ofSetoid_iff_rel]
    change readCode (encode τ) i = readCode (encode τ) j ↔ _
    rw [encode_read, first_eq_iff, eq_comm, τ.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
  apply Finpartition.ext
  ext D
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (decode (encode τ)).nonempty_of_mem_parts h
    rw [← (decode (encode τ)).part_eq_of_mem h hi, he]
    exact τ.part_mem.mpr (mem_univ _)
  · intro h
    obtain ⟨i,hi⟩ := τ.nonempty_of_mem_parts h
    rw [← τ.part_eq_of_mem h hi, ← he]
    exact (decode (encode τ)).part_mem.mpr (mem_univ _)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem covers : ∀ a b c d, validCode (a,b,c,d) → (a,b,c,d) ∈ codes := by decide +kernel

theorem partsList_complete (τ : Part) : τ ∈ partsList := by
  exact List.mem_map.mpr ⟨encode τ, covers _ _ _ _ (encode_valid τ), decode_encode τ⟩

theorem partsList_nodup : partsList.Nodup := by decide +kernel

end PlusFour
