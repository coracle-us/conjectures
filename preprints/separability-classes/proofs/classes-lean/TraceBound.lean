import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Complex.BigOperators

/-!
# Sharp support dimension for ensembles of Hermitian trace-one matrices

Real affine independence implies real linear independence by taking
traces. Taking the adjoint then promotes this to complex linear
independence in the whole space of complex matrices.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section
open Matrix Finset
open scoped ComplexConjugate

abbrev Operator (ι : Type) := Matrix ι ι ℂ

variable {ι α : Type} [Fintype ι] [Fintype α] {p : α → Operator ι}

def Normalized (A : Operator ι) : Prop := A.IsHermitian ∧ A.trace = 1

theorem real_independent (ha : AffineIndependent ℝ p)
    (hp : ∀ i, (p i).trace = 1) : LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have h := congrArg trace hw
  have hsum : ∑ i, w i = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    simpa only [trace_sum, trace_smul, hp, Complex.real_smul, mul_one, trace_zero] using h
  exact ha.eq_zero_of_sum_eq_zero hsum hw i (mem_univ _)

omit [Fintype ι] in
theorem complex_independent (hr : LinearIndependent ℝ p)
    (hp : ∀ i, (p i).IsHermitian) : LinearIndependent ℂ p := by
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro w hw i
  have hs : ∑ j, conj (w j) • p j = 0 := by
    simpa only [conjTranspose_sum, conjTranspose_smul, fun j => (hp j).eq,
      Complex.star_def, conjTranspose_zero] using congrArg conjTranspose hw
  have hre : ∑ j, (w j).re • p j = 0 := by
    change ∑ j, ((w j).re : ℂ) • p j = 0
    simp only [Complex.re_eq_add_conj, div_eq_inv_mul, mul_smul, add_smul,
      ← smul_sum, sum_add_distrib, hw, hs, add_zero, smul_zero]
  have him : ∑ j, (w j).im • p j = 0 := by
    change ∑ j, ((w j).im : ℂ) • p j = 0
    simp only [Complex.im_eq_sub_conj, div_eq_inv_mul, mul_smul, sub_smul,
      ← smul_sum, sum_sub_distrib, hw, hs, sub_zero, smul_zero]
  exact Complex.ext (hr _ hre i) (hr _ him i)

theorem trace_card_bound (hp : ∀ i, Normalized (p i))
    (ha : AffineIndependent ℝ p) : Fintype.card α ≤ (Fintype.card ι)^2 := by
  have h := complex_independent (real_independent ha (fun i => (hp i).2)) (fun i => (hp i).1)
  simpa only [Operator, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two] using
    h.fintype_card_le_finrank

theorem small_support {s : Set (Operator ι)} {ρ : Operator ι}
    (hs : ∀ A ∈ s, Normalized A) (hρ : ρ ∈ convexHull ℝ s) :
    ∃ t : Finset (Operator ι), t.Nonempty ∧ (t : Set _) ⊆ s ∧
      t.card ≤ (Fintype.card ι)^2 ∧ ρ ∈ convexHull ℝ (t : Set _) := by
  let t := Caratheodory.minCardFinsetOfMemConvexHull hρ
  have ht : (t : Set _) ⊆ s := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hρ
  refine ⟨t, Caratheodory.minCardFinsetOfMemConvexHull_nonempty hρ, ht, ?_,
    Caratheodory.mem_minCardFinsetOfMemConvexHull hρ⟩
  rw [← Fintype.card_coe]
  exact trace_card_bound (p := fun x : t => x.val) (fun x => hs x.val (ht x.property))
    (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hρ)

end
end PartitionClasses
