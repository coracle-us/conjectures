import CutFour.ShortModel
import Mathlib.LinearAlgebra.Matrix.Dual

/-! One-coordinate extensions of a principal block. -/

open scoped Matrix ComplexConjugate

namespace CutContact

noncomputable section

variable {J : Type} [Fintype J]
    (D : Matrix (Option J) (Option J) ℂ)

/-- Every vector supported by the principal block lifts to the larger range. -/
private theorem lift_exists (w : J → ℂ) (hw : w ∈ LinearMap.range
    (D.submatrix some some).mulVecLin) :
    ∃ z ∈ LinearMap.range D.mulVecLin, ∀ i, z (some i) = w i := by
  obtain ⟨x, rfl⟩ := hw
  let y : Option J → ℂ := fun p ↦ p.elim 0 x
  refine ⟨D.mulVecLin y, LinearMap.mem_range_self _ _, fun i ↦ ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_option,
    y, Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.submatrix_apply]

variable [DecidableEq J]

/-- When the missing coordinate is free, it can take any prescribed value. -/
theorem free_lift (hfree : Pi.single none (1 : ℂ) ∈ LinearMap.range D.mulVecLin)
    (w : J → ℂ) (hw : w ∈ LinearMap.range (D.submatrix some some).mulVecLin) (η : ℂ) :
    (fun p : Option J ↦ p.elim η w) ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨z, hz, he⟩ := lift_exists D w hw
  have h := (LinearMap.range D.mulVecLin).add_mem hz
    ((LinearMap.range D.mulVecLin).smul_mem (η - z none) hfree)
  convert h using 1
  funext p
  cases p <;> simp [he]

/-- A separating functional, normalized on the missing coordinate, writes the
range as part of a graph over the other coordinates. -/
private theorem graph_row (hfree : Pi.single none (1 : ℂ) ∉ LinearMap.range D.mulVecLin) :
    ∃ R : J → ℂ, ∀ z ∈ LinearMap.range D.mulVecLin,
      z none = R ⬝ᵥ (fun i ↦ z (some i)) := by
  obtain ⟨L, hz, he⟩ := LinearMap.exists_extend_of_notMem
    (0 : LinearMap.range D.mulVecLin →ₗ[ℂ] ℂ) hfree 1
  obtain ⟨A, rfl⟩ := (dotProductEquiv ℂ (Option J)).surjective L
  change A ⬝ᵥ Pi.single none (1 : ℂ) = 1 at he
  rw [dotProduct_single, mul_one] at he
  refine ⟨-(fun i ↦ A (some i)), fun z h ↦ ?_⟩
  have hzero : A ⬝ᵥ z = 0 := DFunLike.congr_fun hz ⟨z,h⟩
  rw [dotProduct, Fintype.sum_option, he, one_mul] at hzero
  rw [neg_dotProduct]
  exact eq_neg_of_add_eq_zero_left hzero

/-- If the extra coordinate is constrained, the whole Hermitian matrix is
the principal block conjugated by the graph embedding. -/
theorem graph_lift (hh : D.IsHermitian)
    (hfree : Pi.single none (1 : ℂ) ∉ LinearMap.range D.mulVecLin) :
    D.rank ≤ (D.submatrix some some).rank ∧
    ∃ R : J → ℂ, R ⬝ᵥ (D.submatrix some some) *ᵥ star R = D none none ∧
      ∀ w ∈ LinearMap.range (D.submatrix some some).mulVecLin,
        (fun p : Option J ↦ p.elim (R ⬝ᵥ w) w) ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨R, hrow⟩ := graph_row D hfree
  let E : Matrix (Option J) J ℂ :=
    Matrix.of fun p ↦ p.elim R (fun i ↦ Pi.single i (1 : ℂ))
  have hcol : ∀ p j, D p j = E p ⬝ᵥ (fun i ↦ D (some i) j) := by
    intro p j
    cases p with
    | none =>
      have h : D.col j ∈ LinearMap.range D.mulVecLin :=
        ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩
      exact hrow (D.col j) h
    | some i =>
      change D (some i) j = Pi.single i (1 : ℂ) ⬝ᵥ (fun k ↦ D (some k) j)
      rw [single_dotProduct, one_mul]
  have hp : D.submatrix id some = E * D.submatrix some some :=
    Matrix.ext fun p j ↦ hcol p (some j)
  have hD : D = E * (D.submatrix some some * Eᴴ) := by
    have h : D = E * D.submatrix some id := Matrix.ext hcol
    have h' := congrArg Matrix.conjTranspose hp
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_submatrix, hh.eq] at h'
    exact h.trans (congrArg (E * ·) h')
  refine ⟨?_, R, ?_, ?_⟩
  · calc
      D.rank = (E * (D.submatrix some some * Eᴴ)).rank := congrArg Matrix.rank hD
      _ ≤ (D.submatrix some some * Eᴴ).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (D.submatrix some some).rank := Matrix.rank_mul_le_left _ _
  · exact (congrArg (fun M : Matrix (Option J) (Option J) ℂ ↦ M none none) hD).symm
  · intro w hw
    obtain ⟨z, hz, he⟩ := lift_exists D w hw
    have he' : z none = R ⬝ᵥ w := by rw [hrow z hz]; simp only [he]
    convert hz using 1
    funext p
    cases p <;> simp [he,he']

end
end CutContact
