import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Simultaneous diagonalization of commuting unitaries

The index type can be infinite. We first show semisimplicity from invariant orthogonal
complements. Mathlib's simultaneous generalized eigenspace decomposition then reduces
to ordinary joint eigenspaces. Orthogonality gives finiteness of the nonzero summands.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open Module.End
open scoped InnerProductSpace ComplexConjugate

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem unitary_semisimple [FiniteDimensional ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    IsSemisimple (U.toLinearEquiv.toLinearMap) := by
  refine isSemisimple_iff.mpr fun p hp ↦ ⟨pᗮ, ?_, p.isCompl_orthogonal⟩
  let T : Module.End ℂ p := U.toLinearEquiv.toLinearMap.restrict hp
  have hinj : Function.Injective T :=
    fun _ _ e ↦ Subtype.ext (U.injective (congrArg Subtype.val e))
  intro x hx y hy
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj ⟨y, hy⟩
  have he : U z = y := congrArg Subtype.val hz
  change ⟪y, U x⟫_ℂ = 0
  rw [← he, U.inner_map_map]
  exact hx z z.property

private theorem eigen_inner (U : H ≃ₗᵢ[ℂ] H) {x y : H} {a b : ℂ}
    (hx : U x = a • x) (hy : U y = b • y) (hne : ⟪x, y⟫_ℂ ≠ 0) :
    conj a * b = 1 := by
  apply mul_right_cancel₀ hne
  rw [one_mul, mul_assoc, ← inner_smul_right, ← inner_smul_left, ← hx, ← hy, U.inner_map_map]

private theorem orthogonal_eigenvectors (U : H ≃ₗᵢ[ℂ] H) {x y : H} {a b : ℂ}
    (hx : U x = a • x) (hy : U y = b • y) (hab : a ≠ b) :
    ⟪x, y⟫_ℂ = 0 := by
  by_contra hne
  have hx0 : x ≠ 0 := fun e ↦ hne (by rw [e, inner_zero_left])
  have h₁ := eigen_inner U hx hx (inner_self_ne_zero.mpr hx0)
  have h₂ := eigen_inner U hx hy hne
  exact hab (left_inv_eq_right_inv (by rw [mul_comm, h₁]) h₂)

variable [FiniteDimensional ℂ H]

private theorem basis_of_orthogonal_family {α : Type} (W : α → Submodule ℂ H)
    (ho : OrthogonalFamily ℂ (fun a ↦ W a) (fun a ↦ (W a).subtypeₗᵢ))
    (hs : iSup W = ⊤) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (f : Fin (Module.finrank ℂ H) → α), ∀ t, b t ∈ W (f t) := by
  classical
  let A := {a : α // W a ≠ ⊥}
  let : Fintype A := (Submodule.finite_ne_bot_of_iSupIndep ho.independent).fintype
  let W' : A → Submodule ℂ H := fun a ↦ W a.val
  have ho' : OrthogonalFamily ℂ (fun a ↦ W' a) (fun a ↦ (W' a).subtypeₗᵢ) :=
    ho.comp Subtype.coe_injective
  have hs' : iSup W' = ⊤ := (iSup_ne_bot_subtype W).trans hs
  have hd : DirectSum.IsInternal W' := ho'.isInternal_iff.mpr (by
    rw [hs', Submodule.top_orthogonal_eq_bot])
  exact ⟨hd.subordinateOrthonormalBasis rfl ho',
    fun t ↦ (hd.subordinateOrthonormalBasisIndex rfl t ho').val,
    fun t ↦ hd.subordinateOrthonormalBasis_subordinate rfl t ho'⟩

/-- A family of pairwise commuting unitaries has a common orthonormal eigenbasis.
There is no cardinality hypothesis on the family, and the space may be zero. -/
theorem common_basis (V : ι → H ≃ₗᵢ[ℂ] H)
    (h : ∀ i j x, V i (V j x) = V j (V i x)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (z : Fin (Module.finrank ℂ H) → ι → ℂ),
      (∀ t i, ‖z t i‖ = 1) ∧ ∀ t i, V i (b t) = z t i • b t := by
  let T : ι → Module.End ℂ H := fun i ↦ (V i).toLinearEquiv.toLinearMap
  let W : (ι → ℂ) → Submodule ℂ H := fun f ↦ ⨅ i, eigenspace (T i) (f i)
  have hm {x : H} {f : ι → ℂ} (hx : x ∈ W f) (i : ι) : V i x = f i • x :=
    mem_eigenspace_iff.mp ((Submodule.mem_iInf (fun j ↦ eigenspace (T j) (f j))).mp hx i)
  have ho : OrthogonalFamily ℂ (fun f ↦ W f) (fun f ↦ (W f).subtypeₗᵢ) := by
    intro f g hfg x y
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
    exact orthogonal_eigenvectors (V i) (hm x.property i) (hm y.property i) hi
  have hc : Pairwise fun i j ↦ Commute (T i) (T j) :=
    fun i j _ ↦ LinearMap.ext (h i j)
  have hs : iSup W = ⊤ := by
    have he (i : ι) (a : ℂ) : maxGenEigenspace (T i) a = eigenspace (T i) a :=
      (unitary_semisimple (V i)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
    simpa only [he] using
      iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        T hc (fun i ↦ iSup_maxGenEigenspace_eq_top (T i))
  obtain ⟨b, z, hb⟩ := basis_of_orthogonal_family W ho hs
  refine ⟨b, z, ?_, fun t i ↦ hm (hb t) i⟩
  intro t i
  have hn := (V i).norm_map (b t)
  rwa [hm (hb t) i, norm_smul, b.orthonormal.1 t, mul_one] at hn

end CutShort
