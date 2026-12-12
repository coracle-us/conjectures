import Schur
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Compact convex hull of the collective orbit

Carathéodory bounds the number of terms in a convex combination by
one more than the real vector space dimension.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace WBBoundary.Collective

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

open WBDispersion WBDispersion.Permutations

variable {α : Type} [Fintype α] [DecidableEq α]

def unitaries (α : Type) [Fintype α] [DecidableEq α] : Set (Matrix α α ℂ) :=
  {U | Uᴴ * U = 1}

theorem compact_unitaries [Nonempty α] : IsCompact (unitaries α) := by
  have hb := isCompact_closedBall (0 : Matrix α α ℂ) 1
  apply hb.of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro U hU
    have hu : Uᴴ * U = 1 := hU
    have h : U ∈ unitary (Matrix α α ℂ) := ⟨hu,mul_eq_one_comm.mp hu⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_coe_unitary ⟨U,h⟩).le

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rotate (U : Square α) (X : Operator ι α) := powerOp U * X * (powerOp U)ᴴ

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
theorem continuous_power : Continuous (powerOp (ι := ι) (α := α)) := by
  apply continuous_matrix
  intro u v
  simp only [powerOp,collective,Matrix.of_apply]
  fun_prop

def orbit (X : Operator ι α) : Set (Operator ι α) :=
  (fun U => rotate U X) '' unitaries α

theorem compact_orbit [Nonempty α] (X : Operator ι α) : IsCompact (orbit X) := by
  unfold orbit
  apply IsCompact.image compact_unitaries
  exact ((continuous_power.mul continuous_const).mul continuous_power.star)

theorem compact_orbit_hull [Nonempty α] (X : Operator ι α) :
    IsCompact (convexHull ℝ (orbit X)) := compact_hull (compact_orbit X)

end WBBoundary.Collective
