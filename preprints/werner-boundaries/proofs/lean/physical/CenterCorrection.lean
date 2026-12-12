import BoundarySection

/-! # The orthogonal correction and its strictly positive circuit reading -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Physical
variable {α β J : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {r a : ℕ} {C ε : ℝ}

def basisVector (i : α) : Local α := EuclideanSpace.single i 1

def centroid (α : Type*) [Fintype α] [DecidableEq α] : Local α :=
  (Fintype.card α:ℂ)⁻¹ • ∑ i : α, basisVector i

def centeredBasis (i : α) : Local α := basisVector i - centroid α

def Pzero (α : Type*) [Fintype α] [DecidableEq α] := gramOf (@centeredBasis α _ _)

theorem center_sum (q : α) : (∑ i : α, centeredBasis i) = 0 := by
  have hn : (Fintype.card α:ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (Nonempty.intro q)).ne'
  rw [show (∑ i : α, centeredBasis i) =
    ∑ i : α, (basisVector i - centroid α) from rfl,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,centroid,smul_inv_smul₀ hn,sub_self]

theorem correction_centered (q : α) : Centered (Pzero α) := gram_centered (center_sum q)

omit [Fintype α] in
theorem coord_basis (i j : α) : basisVector i j = if j = i then 1 else 0 := by
  simp [basisVector,eq_comm]

theorem corrected_entry (i j : α) :
    Pzero α i j = (if i = j then 1 else 0) - (Fintype.card α:ℂ)⁻¹ := by
  have hn : (Fintype.card α:ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (Nonempty.intro i)).ne'
  have he (k l : α) : inner ℂ (basisVector k) (basisVector l) = if k = l then 1 else 0 := by
    simp [PiLp.inner_apply,RCLike.inner_apply,coord_basis]
  have hf (k : α) : inner ℂ (basisVector k) (centroid α) = (Fintype.card α:ℂ)⁻¹ := by
    rw [centroid,inner_smul_right,inner_sum]
    simp [he]
  have hg (k : α) : inner ℂ (centroid α) (basisVector k) = (Fintype.card α:ℂ)⁻¹ := by
    rw [← inner_conj_symm,hf]
    simp
  have hh : inner ℂ (centroid α) (centroid α) = (Fintype.card α:ℂ)⁻¹ := by
    rw [centroid,inner_smul_right]
    change _ * inner ℂ (centroid α) _ = _
    simp [inner_sum,hg,hn]
  change inner ℂ (basisVector i - centroid α) (basisVector j - centroid α) = _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he,hf,hg,hh,sub_self,sub_zero]

theorem center_independent {U : Finset α} (i : α) (hi : i ∈ U)
    (j : α) (hj : j ∉ U) {v : α → ℂ}
    (h : ∑ k ∈ U, v k • centeredBasis k = 0) : v i = 0 := by
  have he : ∑ k ∈ U, v k • basisVector k = (∑ k ∈ U, v k) • centroid α := by
    simp only [centeredBasis,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at h
    exact sub_eq_zero.mp h
  let l : Local α →ₗ[ℂ] ℂ :=
    { toFun := fun u => u i - u j
      map_add' := by intros; simp [add_sub_add_comm]
      map_smul' := by intros; simp [mul_sub] }
  have hlapp (u : Local α) : l u = u i - u j := rfl
  have hd : l (centroid α) = 0 := by
    rw [centroid,map_smul,map_sum]
    simp [hlapp,coord_basis,sum_sub_distrib]
  have hl := congrArg l he
  rw [map_sum,map_smul,hd,smul_zero] at hl
  simp only [map_smul,smul_eq_mul] at hl
  simpa [hlapp,coord_basis,hi,hj,mul_sub,sum_sub_distrib,mul_ite] using hl

def kappa (c : Circuits α r C) := defect c (@centeredBasis α _ _)

theorem kappa_pos (c : Circuits α r C) (hn : r+1 < Fintype.card α) : 0 < kappa c := by
  obtain ⟨U,_,hU⟩ := exists_subset_card_eq (s := (univ:Finset α))
    (show r+1 ≤ (univ:Finset α).card by rw [card_univ]; omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ)
    (by rw [card_univ,hU]; exact hn)
  have hz : ∑ k ∈ U, c.coeff U k • centeredBasis k ≠ 0 := by
    intro h
    have he := center_independent i hi j hj h
    have h1 := c.lower U hU i hi
    rw [he,norm_zero] at h1
    linarith
  exact (Real.sqrt_pos.mp ((norm_pos_iff.mpr hz).trans_le (c.estimate _ hU)))

end WBBoundary.Physical
