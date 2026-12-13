import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Extension of a positive functional from a Hermitian subspace

The cone consists of all matrices whose Hermitian part is positive semidefinite.
Its intersection with the prescribed subspace is exactly the positive cone there.
Adding a sufficiently large scalar multiple of the identity sends every ambient
matrix into this cone, as required by M. Riesz's extension theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutSlater

open scoped Matrix ComplexOrder

variable {ι : Type}

private noncomputable def hermPart : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
  (selfAdjoint.submodule ℝ _).subtype.comp (selfAdjointPart ℝ)

private theorem hermPart_id {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : hermPart A = A :=
  hA.isSelfAdjoint.coe_selfAdjointPart_apply ℝ

private theorem hermPart_hermitian (A : Matrix ι ι ℂ) : (hermPart A).IsHermitian :=
  (selfAdjointPart ℝ A).property

private noncomputable def posCone (ι : Type) : PointedCone ℝ (Matrix ι ι ℂ) where
  carrier := {X | (hermPart X).PosSemidef}
  zero_mem' := by
    change (hermPart 0).PosSemidef
    rw [map_zero]
    exact Matrix.PosSemidef.zero
  add_mem' := by
    intro X Y hX hY
    change (hermPart (X + Y)).PosSemidef
    rw [map_add]
    exact Matrix.PosSemidef.add hX hY
  smul_mem' := by
    rintro ⟨r, hr⟩ X hX
    change (hermPart (r • X)).PosSemidef
    rw [map_smul]
    exact Matrix.PosSemidef.smul hX hr

private theorem cone_iff {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X ∈ posCone ι ↔ X.PosSemidef := by
  change (hermPart X).PosSemidef ↔ _
  rw [hermPart_id hX]

variable [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem shift_into_cone (Y : Matrix ι ι ℂ) :
    ∃ c : ℝ, c • (1 : Matrix ι ι ℂ) + Y ∈ posCone ι := by
  refine ⟨‖hermPart Y‖, ?_⟩
  change (hermPart (‖hermPart Y‖ • (1 : Matrix ι ι ℂ) + Y)).PosSemidef
  rw [map_add, map_smul, hermPart_id Matrix.isHermitian_one]
  have h := (hermPart_hermitian Y).isSelfAdjoint.neg_algebraMap_norm_le_self
  rwa [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add, add_comm] at h

theorem extend_functional (S : Submodule ℝ (Matrix ι ι ℂ))
    (oneS : (1 : Matrix ι ι ℂ) ∈ S) (hS : ∀ X ∈ S, Matrix.IsHermitian X)
    (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ) (hp : ∀ X ∈ S, Matrix.PosSemidef X → 0 ≤ f X) :
    ∃ g : Matrix ι ι ℂ →ₗ[ℝ] ℝ, (∀ X ∈ S, g X = f X) ∧
      ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ g X := by
  have h₁ : ∀ X : S, X.val ∈ posCone ι → 0 ≤ f X.val :=
    fun X hx ↦ hp X.val X.property ((cone_iff (hS X.val X.property)).mp hx)
  have h₂ : ∀ Y : Matrix ι ι ℂ, ∃ X : S, X.val + Y ∈ posCone ι := by
    intro Y
    obtain ⟨c, hc⟩ := shift_into_cone Y
    exact ⟨⟨_, S.smul_mem c oneS⟩, hc⟩
  obtain ⟨g, hg, hpos⟩ := riesz_extension (posCone ι) (f.toPMap S) h₁ h₂
  exact ⟨g, fun X hX ↦ hg ⟨X, hX⟩,
    fun X hX ↦ hpos X ((cone_iff hX.isHermitian).mpr hX)⟩

end CutSlater
