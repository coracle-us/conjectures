import Pencils.Subtract

/-! Scale a nonzero Hermitian perturbation by an eigenvalue of maximum
absolute value. The new kernel meets the range of the perturbation. -/
noncomputable section
namespace Pencils.Extreme
open Matrix Finset WithLp
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]
    {C : Matrix J J K}

theorem diagonal_pos (h : C.IsHermitian) (t : ℝ) (he : ∀ j, t * h.eigenvalues j ≤ 1) :
    (1 - (t : K) • C).PosSemidef := by
  let D := Matrix.diagonal (fun i ↦ (h.eigenvalues i : K))
  let U := Unitary.conjStarAlgAut K (Matrix J J K) h.eigenvectorUnitary
  have hp : (1 - (t : K) • D).PosSemidef := by
    unfold D
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,← RCLike.ofReal_mul]
    exact sub_nonneg.mpr (by exact_mod_cast he i)
  have heq : U (1 - (t : K) • D) = 1 - (t : K) • C := by
    rw [map_sub,map_one,map_smul,show U D = C from h.spectral_theorem.symm]
  rw [← heq]
  exact hp.mul_mul_conjTranspose_same _

theorem spectral_step (h : C.IsHermitian) (hne : C ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ (1 - (t : K) • C).PosSemidef ∧
      ∃ y : J → K, y ≠ 0 ∧ y ∈ C.mulVecLin.range ∧ (1 - (t : K) • C) *ᵥ y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt h.eigenvalues_eq_zero_iff.mp hne)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun k ↦ |h.eigenvalues k|) ⟨i,mem_univ i⟩
  have hj' : h.eigenvalues j ≠ 0 :=
    abs_pos.mp ((abs_pos.mpr hi).trans_le (hj i (mem_univ _)))
  let y : J → K := h.eigenvectorBasis j
  have hy : y ≠ 0 := (ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero j)
  have hcy : C *ᵥ y = (h.eigenvalues j : K) • y := by
    rw [← RCLike.real_smul_eq_coe_smul]
    exact h.mulVec_eigenvectorBasis j
  refine ⟨(h.eigenvalues j)⁻¹,inv_ne_zero hj',diagonal_pos h _ ?_,y,hy,?_,?_⟩
  · intro k
    rw [mul_comm,← div_eq_mul_inv]
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    exact div_le_one_of_le₀ (hj k (mem_univ _)) (abs_nonneg _)
  · exact (Submodule.smul_mem_iff _ (RCLike.ofReal_ne_zero.mpr hj')).mp ⟨y,hcy⟩
  · rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hcy,RCLike.ofReal_inv,
      inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hj'),sub_self]

end Pencils.Extreme
