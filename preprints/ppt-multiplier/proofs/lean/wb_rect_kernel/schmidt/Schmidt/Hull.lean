import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

/-!
# Finite mixtures on a compact orbit

Carathéodory's theorem bounds the number of terms. The corresponding
compact simplices then give compactness of the actual convex hull.
No limit ensembles are needed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Set

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {S : Set E} {x : E}

theorem finite_mixture (h : x ∈ convexHull ℝ S) :
    ∃ n ≤ Module.finrank ℝ E + 1, ∃ w : Fin n → ℝ, ∃ z : Fin n → E,
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ S) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι,hι,z,w,hz,hi,hp,hw,hx⟩ := eq_pos_convex_span_of_mem_convexHull h
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,hi.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le _) 1),w ∘ e,z ∘ e,fun i => hp _,?_,fun i => hz ⟨_,rfl⟩,?_⟩
  · exact (e.sum_comp w).trans hw
  · exact (e.sum_comp (fun i => w i • z i)).trans hx

def mixtures (S : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ {z : Fin n → E | ∀ i, z i ∈ S})

theorem convexHull_mixtures (S : Set E) :
    convexHull ℝ S = ⋃ n ∈ Iic (Module.finrank ℝ E + 1), mixtures S n := by
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · intro h
    obtain ⟨n,hn,w,z,hp,hw,hz,hx⟩ := finite_mixture h
    exact ⟨n,hn,(w,z),⟨⟨fun i => (hp i).le,hw⟩,hz⟩,hx⟩
  · rintro ⟨n,_,⟨w,z⟩,⟨⟨hp,hw⟩,hz⟩,hx⟩
    exact mem_convexHull_of_exists_fintype w z hp hw hz hx

theorem compact_convexHull [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  rw [convexHull_mixtures]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ => ?_
  have hz : IsCompact {z : Fin n → E | ∀ i, z i ∈ S} := isCompact_pi_infinite fun _ => h
  exact ((isCompact_stdSimplex ℝ (Fin n)).prod hz).image (by fun_prop)

end Schmidt
