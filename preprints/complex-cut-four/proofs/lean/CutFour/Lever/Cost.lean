import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
## Solving on the range

An arbitrary linear choice of solution on the range suffices.  The quadratic
form on the range of a Hermitian matrix is independent of this choice.
-/

open Matrix
open scoped ComplexOrder

namespace CutLever

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_solver (C : Matrix ι ι ℂ) :
    ∃ Z : Matrix ι ι ℂ, ∀ y : ι → ℂ, C *ᵥ Z *ᵥ C *ᵥ y = C *ᵥ y := by
  let f := C.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (g.comp r), fun y => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  let z := f.rangeRestrict y
  have hz : r (f y) = z := DFunLike.congr_fun hr z
  change f (g (r (f y))) = f y
  rw [hz]
  exact congrArg Subtype.val (show f.rangeRestrict (g z) = z from DFunLike.congr_fun hg z)

/-- A simultaneous choice of solutions for every target in the range. -/
noncomputable def solver (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Classical.choose (exists_solver C)

lemma solver_apply (C : Matrix ι ι ℂ) (y : ι → ℂ) :
    C *ᵥ solver C *ᵥ C *ᵥ y = C *ᵥ y :=
  Classical.choose_spec (exists_solver C) y

lemma solve_on_range (C : Matrix ι ι ℂ) (x : ι → ℂ) (hm : ∃ y, C *ᵥ y = x) :
    C *ᵥ solver C *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hm
  exact solver_apply C y

lemma trace_solver (C Z : Matrix ι ι ℂ)
    (hZ : ∀ y : ι → ℂ, C *ᵥ Z *ᵥ C *ᵥ y = C *ᵥ y) :
    (Z * C).trace = (C.rank : ℂ) := by
  have hp : LinearMap.IsProj C.mulVecLin.range (C * Z).toLin' := by
    constructor
    · intro x
      refine ⟨Z *ᵥ x, ?_⟩
      rw [mulVecLin_apply, toLin'_apply, mulVec_mulVec]
    · rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, toLin'_apply, ← mulVec_mulVec]
      exact hZ y
  rw [Matrix.trace_mul_comm, ← Matrix.trace_toLin'_eq, hp.trace]
  rfl

/-- On the range, the real quadratic form obtained by solving C y = x. -/
noncomputable def cost (C : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ solver C *ᵥ x).re

omit [DecidableEq ι] in
lemma dot_swap {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (u v : ι → ℂ) :
    star (C *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ C *ᵥ v := by
  rw [star_mulVec, hC.eq, ← dotProduct_mulVec]

theorem cost_eq_of_solve (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    {y : ι → ℂ} (hy : C *ᵥ y = x) : cost C x = (star x ⬝ᵥ y).re := by
  rw [cost, ← hy, dot_swap hC.isHermitian, solver_apply, dot_swap hC.isHermitian]

lemma cost_dot (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    {y : ι → ℂ} (hy : C *ᵥ y = x) : star x ⬝ᵥ y = (cost C x : ℂ) := by
  rw [cost_eq_of_solve C x hC hy, ← hy, dot_swap hC.isHermitian]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg y)).2.symm

theorem cost_pos (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosSemidef)
    (hx : x ≠ 0) (hm : ∃ y, C *ᵥ y = x) : 0 < cost C x := by
  obtain ⟨y, hy⟩ := hm
  rw [cost_eq_of_solve C x hC hy, ← hy, dot_swap hC.isHermitian]
  have hn : star y ⬝ᵥ C *ᵥ y ≠ 0 := fun h =>
    hx (hy.symm.trans ((hC.dotProduct_mulVec_zero_iff y).mp h))
  exact (Complex.pos_iff.mp (lt_of_le_of_ne (hC.dotProduct_mulVec_nonneg _) hn.symm)).1

lemma inv_solve (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosDef) : C *ᵥ C⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC.isUnit), one_mulVec]

theorem cost_eq_inv (C : Matrix ι ι ℂ) (x : ι → ℂ) (hC : C.PosDef) :
    cost C x = (star x ⬝ᵥ C⁻¹ *ᵥ x).re :=
  cost_eq_of_solve C x hC.posSemidef (inv_solve C x hC)

end CutLever
