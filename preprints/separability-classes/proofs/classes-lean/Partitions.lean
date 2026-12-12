import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.UpperLower.Closure
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Partitions and labelled colorings

Partitions are equivalence relations, ordered by inclusion. A coloring
whose kernel is P is precisely an injection of P's blocks into the palette.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PartitionClasses
noncomputable section

variable {α : Type} {P Q : Setoid α}

scoped instance partitionFinite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun P : Setoid α => P.r) fun _ _ h =>
    Setoid.ext fun i j => Iff.of_eq (congrFun (congrFun h i) j)

def blocks (P : Setoid α) := Nat.card (Quotient P)

def collapse (h : P ≤ Q) : Quotient P → Quotient Q :=
  Quotient.map' id (fun _ _ hxy => h hxy)

theorem collapse_surjective (h : P ≤ Q) : Function.Surjective (collapse h) := by
  intro x
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact ⟨Quotient.mk P a, rfl⟩

theorem antitone_blocks [Finite α] : Antitone (blocks (α := α)) :=
  fun _ _ h => Nat.card_le_card_of_surjective _ (collapse_surjective h)

theorem eq_of_refinement [Finite α] (h : P ≤ Q) (he : blocks P = blocks Q) : P = Q := by
  have hi := ((Nat.bijective_iff_surjective_and_card (collapse h)).mpr
    ⟨collapse_surjective h, he⟩).1
  apply le_antisymm h
  intro x y hxy
  exact Quotient.eq.mp (hi (a₁ := Quotient.mk P x) (a₂ := Quotient.mk P y)
    (Quotient.eq.mpr hxy))

def atLeast (α : Type) [Finite α] (k : ℕ) : LowerSet (Setoid α) :=
  ⟨{P | k ≤ blocks P}, fun _ _ h hp => le_trans hp (antitone_blocks h)⟩

theorem maximal_atLeast [Finite α] {k : ℕ} (h : blocks P = k) :
    Maximal (· ∈ atLeast α k) P := by
  refine ⟨le_of_eq h.symm, ?_⟩
  intro Q hQ hpq
  have hb : blocks P = blocks Q := le_antisymm (h ▸ hQ) (antitone_blocks hpq)
  exact (eq_of_refinement hpq hb).ge

def coloringFiber (P : Setoid α) (k : ℕ) :
    (Quotient P ↪ Fin k) ≃ {f : α → Fin k // Setoid.ker f = P} := by
  let g : (Quotient P ↪ Fin k) → {f : α → Fin k // Setoid.ker f = P} :=
    fun e => ⟨fun a => e (Quotient.mk P a), Setoid.ext fun x y =>
      e.injective.eq_iff.trans Quotient.eq⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro e f h
    apply Function.Embedding.ext
    intro q
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
    exact congrFun (congrArg Subtype.val h) a
  · rintro ⟨f,rfl⟩
    exact ⟨⟨Setoid.kerLift f, Setoid.kerLift_injective f⟩, rfl⟩

theorem count_colorings (α : Type) [Fintype α] [Fintype (Setoid α)] (k : ℕ) :
    ∑ P : Setoid α, k.descFactorial (blocks P) = k ^ Fintype.card α := by
  classical
  let (P : Setoid α) : Fintype (Quotient P) := Fintype.ofFinite _
  let e : (Σ P : Setoid α, Quotient P ↪ Fin k) ≃ (α → Fin k) :=
    (Equiv.sigmaCongrRight fun P => coloringFiber P k).trans
      (Equiv.sigmaFiberEquiv Setoid.ker)
  simpa only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fun, blocks, Nat.card_eq_fintype_card] using Fintype.card_congr e

end
end PartitionClasses
