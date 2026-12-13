import Pencils.Inverse

/-! Exact rank reduction along a nonzero vector in the column space of a
positive semidefinite matrix over either real or complex scalars. -/
noncomputable section
namespace Pencils.Reduction
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J]

theorem rank_add_bound (A B : Matrix J J K) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Nat.le_add_right _ _).trans hd.le)

theorem rank_strict {A B Q : Matrix J J K} (h : Q * A = B) (y : J → K)
    (hy : A *ᵥ y ≠ 0) (hz : B *ᵥ y = 0) : B.rank < A.rank := by
  have hk : A.mulVecLin.ker < B.mulVecLin.ker := by
    refine ⟨?_,fun he ↦ hy (he (show y ∈ B.mulVecLin.ker from hz))⟩
    intro x hx
    change A *ᵥ x = 0 at hx
    change B *ᵥ x = 0
    rw [← h,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  have hd := Submodule.finrank_lt_finrank_of_lt hk
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.rank,Matrix.rank]
  omega

theorem vec_action (u v w : J → K) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  funext i
  simp only [Matrix.mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem positive_norm {M : Matrix J J K} (h : M.PosSemidef)
    {y : J → K} (hy : M *ᵥ y ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ star (M *ᵥ y) ⬝ᵥ y = (q : K) := by
  have hp : 0 < star y ⬝ᵥ M *ᵥ y :=
    lt_of_le_of_ne (h.dotProduct_mulVec_nonneg y) (Ne.symm (mt (h.dotProduct_mulVec_zero_iff y).mp hy))
  obtain ⟨hr,hi⟩ := RCLike.pos_iff.mp hp
  refine ⟨_,hr,?_⟩
  rw [star_mulVec,h.isHermitian.eq,← Matrix.dotProduct_mulVec]
  simpa [hi] using (RCLike.re_add_im (star y ⬝ᵥ M *ᵥ y)).symm

variable [DecidableEq J]

theorem subtract_rank {M : Matrix J J K} (h : M.PosSemidef)
    {w : J → K} (hw : w ≠ 0) (hr : w ∈ M.mulVecLin.range) :
    ∃ c : ℝ, 0 < c ∧
      (M - (c : K) • vecMulVec w (star w)).PosSemidef ∧
      (M - (c : K) • vecMulVec w (star w)).rank + 1 = M.rank := by
  obtain ⟨y,hy⟩ := hr
  change M *ᵥ y = w at hy
  obtain ⟨q,hq,hq'⟩ := positive_norm h (y := y) (by rw [hy]; exact hw)
  rw [hy] at hq'
  let c := q⁻¹
  let P := (1 : Matrix J J K) - (c : K) • vecMulVec y (star w)
  let B := M - (c : K) • vecMulVec w (star w)
  have hp : M * P = B := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec,hy]
  have hb : Bᴴ = B := by
    simp only [B,Matrix.conjTranspose_sub,h.isHermitian.eq,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_vecMulVec,star_star]
    rw [RCLike.star_def,RCLike.conj_ofReal]
  have hp' : Pᴴ * M = B := by
    simpa only [Matrix.conjTranspose_mul,h.isHermitian.eq,hb] using congrArg Matrix.conjTranspose hp
  have hb' : B *ᵥ y = 0 := by
    unfold B
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,vec_action,hq',hy,
      smul_smul,show c = q⁻¹ from rfl,RCLike.ofReal_inv,
      inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hq.ne'),one_smul,sub_self]
  have he : Pᴴ * M * P = B := by
    rw [hp']
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      Matrix.mul_vecMulVec,hb',zero_vecMulVec,smul_zero,sub_zero]
  refine ⟨c,inv_pos.mpr hq,show B.PosSemidef from he ▸ h.conjTranspose_mul_mul_same P,?_⟩
  have hlt := rank_strict hp' y (by rw [hy]; exact hw) hb'
  have hle := rank_add_bound B ((c : K) • vecMulVec w (star w))
  have he' : B + (c : K) • vecMulVec w (star w) = M := sub_add_cancel _ _
  rw [he',← Matrix.smul_vecMulVec] at hle
  have hone := rank_vecMulVec_le ((c : K) • w) (star w)
  change B.rank + 1 = M.rank
  omega

end Pencils.Reduction
