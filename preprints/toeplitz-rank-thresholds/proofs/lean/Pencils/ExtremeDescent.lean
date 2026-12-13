import Pencils.ExtremeSupport

/-! Drop rank in the direction of any nonproportional supported Hermitian
matrix. A signed scalar is allowed because the direction can be indefinite. -/
noncomputable section
namespace Pencils.Extreme
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]
    {M P : Matrix J J K}

theorem rank_step (hm : M.PosSemidef) (hp : P.IsHermitian)
    (hr : P.mulVecLin.range ≤ M.mulVecLin.range) (hn : P ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ (M - (t : K) • P).PosSemidef ∧
      (M - (t : K) • P).rank < M.rank := by
  obtain ⟨B,C,hB,hC,hc,hbc⟩ := support_factor hm hp hr
  have hc' : C ≠ 0 := fun h ↦ hn (by rw [hC,h,Matrix.mul_zero,Matrix.zero_mul])
  obtain ⟨t,ht,hp',y,hy,hr',hz⟩ := spectral_step hc hc'
  have he : Bᴴ * (1 - (t : K) • C) * B = M - (t : K) • P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
      ← hB,← hC]
  refine ⟨t,ht,he ▸ hp'.conjTranspose_mul_mul_same B,?_⟩
  obtain ⟨z,hz'⟩ := hbc hr'
  change B *ᵥ z = y at hz'
  obtain ⟨Q,hQ⟩ := left_factor hm.isHermitian hp hr (t : K)
  apply Reduction.rank_strict hQ z
  · intro h
    rw [hB] at h
    have hk : z ∈ (Bᴴ * B).mulVecLin.ker := h
    rw [Matrix.ker_mulVecLin_conjTranspose_mul_self] at hk
    exact hy (hz'.symm.trans hk)
  · rw [← he,← Matrix.mulVec_mulVec,hz',← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

theorem descent (hm : M.PosSemidef) (hp : P.IsHermitian)
    (hr : P.mulVecLin.range ≤ M.mulVecLin.range) (hn : ¬ ∃ c : ℝ, P = (c : K) • M) :
    ∃ t : ℝ, t ≠ 0 ∧ (M - (t : K) • P).PosSemidef ∧ (M - (t : K) • P) ≠ 0 ∧
      (M - (t : K) • P).rank < M.rank ∧
      (M - (t : K) • P).mulVecLin.range ≤ M.mulVecLin.range := by
  have hne : P ≠ 0 := fun h ↦ hn ⟨0,by simp [h]⟩
  obtain ⟨t,ht,hn',hr'⟩ := rank_step hm hp hr hne
  refine ⟨t,ht,hn',?_,hr',supported_difference hr _⟩
  intro h
  refine hn ⟨t⁻¹,?_⟩
  rw [sub_eq_zero.mp h,RCLike.ofReal_inv,inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr ht)]

omit [DecidableEq J] in
theorem nonnegative_factor (hm : M.PosSemidef) (hp : P.PosSemidef)
    (h : ∃ c : ℝ, P = (c : K) • M) : ∃ c : ℝ, 0 ≤ c ∧ P = (c : K) • M := by
  obtain ⟨c,rfl⟩ := h
  by_cases he : M = 0
  · exact ⟨0,le_rfl,by simp [he]⟩
  have ht := lt_of_le_of_ne hm.trace_nonneg (Ne.symm (mt hm.trace_eq_zero_iff.mp he))
  have hc := (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  rw [Matrix.trace_smul,smul_eq_mul,RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,
    zero_mul,sub_zero] at hc
  exact ⟨c,nonneg_of_mul_nonneg_left hc (RCLike.pos_iff.mp ht).1,rfl⟩

end Pencils.Extreme
