import Gauge
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compact enclosures for trace-normalized products

An entrywise bound on factors of positive matrices suffices. We do not
require every element of the enclosing compact set to have trace one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker Matrix.Norms.Elementwise
namespace Bell.Gauge

section Combinations

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def convexSums (S : Set E) (n : ℕ) : Set E :=
  (fun t : (Fin n → ℝ) × (Fin n → E) => ∑ i, t.1 i • t.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.univ.pi (fun _ : Fin n => S))

theorem convexSums_subset (S : Set E) (n : ℕ) : convexSums S n ⊆ convexHull ℝ S := by
  rintro x ⟨⟨w,z⟩,⟨hw,hz⟩,he⟩
  exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (Set.mem_univ _)) he

theorem caratheodory [FiniteDimensional ℝ E] (S : Set E) :
    convexHull ℝ S = ⋃ n : Fin (Module.finrank ℝ E + 2), convexSums S n := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (fun _ => convexSums_subset _ _))
  intro x hx
  obtain ⟨J,_,z,w,hz,hi,hw,hn,hs⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hb : Fintype.card J < Module.finrank ℝ E + 2 :=
    Nat.lt_succ_of_le (hi.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le _) 1))
  let e := (Fintype.equivFin J).symm
  refine Set.mem_iUnion.mpr ⟨⟨Fintype.card J,hb⟩,(w ∘ e,z ∘ e),⟨?_,?_⟩,?_⟩
  · exact ⟨fun i => (hw _).le,(Equiv.sum_comp e w).trans hn⟩
  · exact fun i _ => hz ⟨e i,rfl⟩
  exact (Equiv.sum_comp e (fun i => w i • z i)).trans hs

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem hull_compact [FiniteDimensional ℝ E] {S : Set E} (h : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rw [caratheodory]
  apply isCompact_iUnion
  intro n
  apply IsCompact.image
  · exact (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => h)
  fun_prop

end Combinations

variable {α β ι : Type} [Fintype α]

def localSet (α : Type) [Fintype α] : Set (Lab α) :=
  (fun T : Lab α => Tᴴ*T) '' Metric.closedBall 0 1

theorem localCompact (α : Type) [Fintype α] : IsCompact (localSet α) := by
  apply IsCompact.image (isCompact_closedBall _ _)
  fun_prop

theorem localPSD {A : Lab α} (ha : A ∈ localSet α) : A.PosSemidef := by
  obtain ⟨T,_,rfl⟩ := ha
  exact posSemidef_conjTranspose_mul_self _

theorem gram_trace (T : Lab α) :
    (Tᴴ*T).trace.re = ∑ j, ∑ i, ‖T i j‖^2 := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.re_sum,Complex.sq_norm,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  simp

theorem local_mem {A : Lab α} (ha : A.PosSemidef) (ht : A.trace.re ≤ 1) :
    A ∈ localSet α := by
  classical
  obtain ⟨T,rfl⟩ := psd_factor ha
  refine ⟨T,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  rw [gram_trace] at ht
  intro i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  apply le_trans _ ht
  exact (single_le_sum (f := fun i => ‖T i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun j => ∑ i, ‖T i j‖^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ j))

def productSet (β ι : Type) [Fintype β] [Fintype ι] : Set (Full β ι) :=
  (fun p : Lab β × (ι → Small) => p.1 ⊗ₖ singletons p.2) ''
    (localSet β ×ˢ Set.univ.pi (fun _ => localSet (Fin 2)))

theorem productCompact (β ι : Type) [Fintype β] [Fintype ι] :
    IsCompact (productSet β ι) := by
  apply IsCompact.image ((localCompact β).prod (isCompact_univ_pi
    (fun _ : ι => localCompact (Fin 2))))
  apply continuous_matrix
  rintro ⟨x,p⟩ ⟨y,q⟩
  simp only [kronecker_apply,singletons_apply]
  fun_prop

theorem product_separable [Fintype β] [Fintype ι] {X : Full β ι}
    (hx : X ∈ productSet β ι) : Separable X := by
  obtain ⟨⟨A,D⟩,⟨ha,hd⟩,rfl⟩ := hx
  exact Separable.product (localPSD ha) (fun i => localPSD (hd i (Set.mem_univ _)))

end Bell.Gauge
