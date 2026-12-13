import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact convex hulls by the finite-dimensional Carathéodory bound

Adapted from this repository's `applications-lean/TrineCompactHull.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
namespace CutShort

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def combinations (s : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.univ.pi (fun _ : Fin n => s))

theorem compact_combinations {s : Set E} (h : IsCompact s) (n : ℕ) :
    IsCompact (combinations s n) := by
  unfold combinations
  apply IsCompact.image
  · exact (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => h)
  · fun_prop

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem combinations_subset (s : Set E) (n : ℕ) : combinations s n ⊆ convexHull ℝ s := by
  rintro y ⟨⟨w,z⟩,⟨hw,hz⟩,he⟩
  exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (Set.mem_univ _)) he

theorem compact_hull [FiniteDimensional ℝ E] {s : Set E} (h : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s = ⋃ n : Fin (Module.finrank ℝ E + 2), combinations s n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι,fi,z,w,hz,hi,hw,hn,hs⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hb : Fintype.card ι < Module.finrank ℝ E + 2 :=
        Nat.lt_succ_of_le (hi.card_le_finrank_succ.trans (Nat.add_le_add_right
          (Submodule.finrank_le _) 1))
      let f := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι,hb⟩, (w ∘ f,z ∘ f),⟨?_,?_⟩,?_⟩
      · exact ⟨fun i => (hw _).le,(Equiv.sum_comp f w).trans hn⟩
      · exact fun i _ => hz ⟨f i,rfl⟩
      · exact (Equiv.sum_comp f (fun i => w i • z i)).trans hs
    · apply Set.iUnion_subset
      exact fun n => combinations_subset _ _
  rw [he]
  exact isCompact_iUnion fun i => compact_combinations h _

end CutShort

