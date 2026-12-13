import CutFour.ExampleRigid

/-! # The rank-four lift is extreme in the set of feasible six-row matrices -/

open CutShort
open scoped Matrix ComplexOrder ComplexConjugate

namespace CutExample

noncomputable section

/-- At a point in an open segment of PSD matrices, either endpoint
annihilates the kernel of the point. Here only the left endpoint is needed. -/
theorem endpoint_kernel {J : Type} [Fintype J] {X Y Z : Matrix J J ℂ}
    (hy : Y.PosSemidef) (hz : Z.PosSemidef) (hs : X ∈ openSegment ℝ Y Z)
    (v : J → ℂ) (hv : X *ᵥ v = 0) : Y *ᵥ v = 0 := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := hs
  have hp := hy.smul ha.le
  have hq := hz.smul hb.le
  have he : star v ⬝ᵥ (a • Y) *ᵥ v + star v ⬝ᵥ (b • Z) *ᵥ v = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv, dotProduct_zero]
  have ht := ((add_eq_zero_iff_of_nonneg (hp.dotProduct_mulVec_nonneg v)
    (hq.dotProduct_mulVec_nonneg v)).mp he).1
  have hm := (hp.dotProduct_mulVec_zero_iff v).mp ht
  rw [Matrix.smul_mulVec] at hm
  exact (smul_eq_zero.mp hm).resolve_left ha.ne'

/-- Compress a Hermitian matrix supported in the given Gram range using
any left inverse of the factor. -/
theorem factor_supported {J K : Type} [Fintype J] [Fintype K] [DecidableEq K]
    (F : Matrix J K ℂ) (C : Matrix K J ℂ) (hc : C * F = 1)
    (Y : Matrix J J ℂ) (hh : Y.IsHermitian)
    (hk : ∀ v, (F * Fᴴ) *ᵥ v = 0 → Y *ᵥ v = 0) :
    F * (C * Y * Cᴴ) * Fᴴ = Y := by
  let P := F * C
  have hf : P * F = F := by rw [show P = F * C from rfl, Matrix.mul_assoc, hc, Matrix.mul_one]
  have hp : F * Fᴴ * Pᴴ = F * Fᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hf]
  have hy : Y * Pᴴ = Y := by
    apply Matrix.mulVec_injective
    funext v
    have h := hk (Pᴴ *ᵥ v - v) (by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hp, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec] at h
    exact sub_eq_zero.mp h
  have hy' : P * Y = Y := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.eq] using
      congrArg Matrix.conjTranspose hy
  calc
    F * (C * Y * Cᴴ) * Fᴴ = P * Y * Pᴴ := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Y := by rw [hy', hy]

/-- Among feasible matrices supported in its range, the example is unique. -/
theorem feasible_unique (Y : Six) (hy : Y.PosSemidef) (hp : Paired Y)
    (hk : ∀ v, T *ᵥ v = 0 → Y *ᵥ v = 0) : Y = T := by
  have he := factor_supported A B BA Y hy.isHermitian hk
  have h := supported_unique (B * Y * Bᴴ) (hy.mul_mul_conjTranspose_same B).isHermitian
    (he.symm ▸ hp)
  rw [h, Matrix.mul_one] at he
  exact he.symm

theorem T_extreme : T ∈ ({M : Six | M.PosSemidef ∧ Paired M} : Set Six).extremePoints ℝ := by
  refine ⟨T_feasible, ?_⟩
  intro Y hY Z hZ hs
  exact feasible_unique Y hY.1 hY.2 (endpoint_kernel hY.1 hZ.1 hs)

end
end CutExample
