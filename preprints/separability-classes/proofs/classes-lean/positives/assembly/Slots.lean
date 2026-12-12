import Coordinates

/-!
# Local flags and their capacity

At site i the map sends a flag and a color into the first
(dᵢ / q)q coordinates. No divisibility is required for the capacity
bound. Different tuples of flags have disjoint images.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} {d : α → ℕ} {q : ℕ}

abbrev Flag (d : α → ℕ) (q : ℕ) := Word (fun i => d i / q)

def slot (d : α → ℕ) (q : ℕ) (l : Flag d q) : Coord (uniform α q) d :=
  fun i => ⟨fun a => Fin.castLE (Nat.div_mul_le_self (d i) q) (finProdFinEquiv (l i, a)),
    fun _ _ h => congrArg Prod.snd
      (finProdFinEquiv.injective (Fin.castLE_injective (Nat.div_mul_le_self (d i) q) h))⟩

def record (d : α → ℕ) (q : ℕ) (p : Flag d q × Color α q) : Word d :=
  includeWord (slot d q p.1) p.2

theorem record_injective (d : α → ℕ) (q : ℕ) : Function.Injective (record d q) := by
  rintro ⟨l, u⟩ ⟨m, v⟩ he
  have hp (i : α) : (l i, u i) = (m i, v i) :=
    finProdFinEquiv.injective (Fin.castLE_injective (Nat.div_mul_le_self (d i) q)
      (congrFun he i))
  exact Prod.ext (funext fun i => congrArg Prod.fst (hp i))
    (funext fun i => congrArg Prod.snd (hp i))

theorem slot_unique {l m : Flag d q} {u v : Color α q}
    (he : includeWord (slot d q l) u = includeWord (slot d q m) v) : l = m :=
  congrArg Prod.fst (record_injective d q (a₁ := (l,u)) (a₂ := (m,v)) he)

theorem flag_capacity [Fintype α] [DecidableEq α] (d : α → ℕ) (q : ℕ) :
    Fintype.card (Flag d q) = ∏ i, d i / q := by
  simp only [Flag, Word, Fintype.card_pi, Fintype.card_fin]

theorem read_other [NeZero q] {l m : Flag d q} (h : l ≠ m) (B : Space α q) :
    readBlock (slot d q l) (place (slot d q m) B) = 0 := by
  ext u v
  apply place_outside
  intro hw
  obtain ⟨w, he⟩ := hw.1
  exact h (slot_unique he).symm

variable {β : Type} [Fintype β] [NeZero q]

def assemble (c : β ↪ Flag d q) (B : β → Space α q) : Op d :=
  ∑ b, place (slot d q (c b)) (B b)

theorem read_assemble (c : β ↪ Flag d q) (B : β → Space α q) (b : β) :
    readBlock (slot d q (c b)) (assemble c B) = B b := by
  rw [assemble, map_sum, Fintype.sum_eq_single b, read_place]
  intro b' hb
  exact read_other (fun he => hb (c.injective he.symm)) _

theorem assemble_trace [Fintype α] [DecidableEq α] (c : β ↪ Flag d q)
    (B : β → Space α q) : (assemble c B).trace = ∑ b, (B b).trace := by
  simp only [assemble, trace_sum, place_trace]

theorem assemble_mixed [Fintype α] (c : β ↪ Flag d q) (B : β → Space α q)
    (L : Ideal α) :
    assemble c B ∈ mixed d L ↔ ∀ b, B b ∈ mixed (uniform α q) L := by
  constructor
  · intro h b
    rw [← read_assemble c B b]
    exact read_mixed _ h
  · intro h
    exact Submodule.sum_mem _ fun b _ => place_mixed _ (h b)

end
end PartitionClasses.Labels
