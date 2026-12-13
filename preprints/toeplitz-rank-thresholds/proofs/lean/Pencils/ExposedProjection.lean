import Pencils.ExposedPairing

/-! A Hermitian idempotent with kernel exactly the prescribed column space. -/
noncomputable section
namespace Pencils.Exposure
open Matrix
open scoped ComplexOrder

variable {J K : Type} [RCLike K] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem adjoint_range (M : Matrix J J K) :
    Mᴴ.mulVecLin.range ≤ (Mᴴ * M).mulVecLin.range := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).ge
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · change Mᴴ.rank ≤ (Mᴴ * M).rank
    rw [Matrix.rank_conjTranspose,Matrix.rank_conjTranspose_mul_self]

theorem projection (M : Matrix J J K) :
    ∃ Q : Matrix J J K, Qᴴ = Q ∧ Q * Q = Q ∧ Q * M = 0 ∧
      Q.mulVecLin.ker = M.mulVecLin.range := by
  obtain ⟨A,hA⟩ := Extreme.support_lift (adjoint_range M)
  let D := M * Aᴴ * Mᴴ
  have hD : D * M = M := by
    simpa only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hA
  have hadj : Dᴴ = M * A * Mᴴ := by
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hid : D * Dᴴ = Dᴴ := by
    rw [hadj,← Matrix.mul_assoc,← Matrix.mul_assoc,hD]
  have hherm : Dᴴ = D := by
    have he := congrArg Matrix.conjTranspose hid
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hid] at he
    exact he
  rw [hherm] at hid
  have hz : (1 - D) * M = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hD,sub_self]
  refine ⟨1 - D,?_,?_,hz,?_⟩
  · rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hherm]
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hid,sub_self,sub_zero]
  · refine le_antisymm ?_ ?_
    · intro x hx
      change (1 - D) *ᵥ x = 0 at hx
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hx
      refine ⟨(Aᴴ * Mᴴ) *ᵥ x,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc]
      exact hx.symm
    · rintro _ ⟨x,rfl⟩
      change (1-D) *ᵥ M *ᵥ x = 0
      rw [Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]

omit [DecidableEq J] in
theorem projection_rank {Q M : Matrix J J K} (h : Q.mulVecLin.ker = M.mulVecLin.range) :
    Q.rank + M.rank = Fintype.card J := by
  rw [Matrix.rank,Matrix.rank,← h,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]

theorem annihilator_iff {Q M : Matrix J J K} (h : Q.mulVecLin.ker = M.mulVecLin.range)
    (P : Matrix J J K) : Q * P = 0 ↔ P.mulVecLin.range ≤ M.mulVecLin.range := by
  rw [← h]
  constructor
  · rintro he _ ⟨x,rfl⟩
    change Q *ᵥ P *ᵥ x = 0
    rw [Matrix.mulVec_mulVec,he,Matrix.zero_mulVec]
  · intro he
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec]
    exact he (LinearMap.mem_range_self _ _)

end Pencils.Exposure
