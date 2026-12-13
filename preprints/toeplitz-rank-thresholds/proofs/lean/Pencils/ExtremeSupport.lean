import Pencils.ExtremeSpectrum

/-! A Hermitian matrix supported on the range of M can be written in the
same Gram coordinates as M. This construction needs no invertibility. -/
noncomputable section
namespace Pencils.Extreme
open Matrix
open scoped ComplexOrder MatrixOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]
    {M P : Matrix J J K}

theorem support_lift (hr : P.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A, M * A * P = P := by
  let f := M.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s,hs⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨Matrix.toLin'.symm (g ∘ₗ s),?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  let v : f.range := ⟨P.mulVecLin x,hr (LinearMap.mem_range_self _ _)⟩
  have h₁ : s v.val = v := LinearMap.congr_fun hs v
  have h₂ : f (g v) = v.val := congrArg Subtype.val (LinearMap.congr_fun hg v)
  change f (g (s v.val)) = v.val
  rw [h₁,h₂]

theorem support_factor (hm : M.PosSemidef) (hp : P.IsHermitian)
    (hr : P.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ B C : Matrix J J K, M = Bᴴ * B ∧ P = Bᴴ * C * B ∧ C.IsHermitian ∧
      C.mulVecLin.range ≤ B.mulVecLin.range := by
  obtain ⟨A,hA⟩ := support_lift hr
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let C := B * A * P * (B * A)ᴴ
  refine ⟨B,C,hB,?_,?_,?_⟩
  · have ht : P * (M*A)ᴴ = P := by
      simpa only [Matrix.conjTranspose_mul,hp.eq] using congrArg Matrix.conjTranspose hA
    calc
      P = M*A * P * (M*A)ᴴ := by rw [hA,ht]
      _ = Bᴴ * C * B := by
        unfold C
        simp only [hB,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  · unfold C
    exact show (B * A * P * (B * A)ᴴ)ᴴ = _ by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hp.eq,Matrix.mul_assoc]
  · unfold C
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

omit [DecidableEq J] in
theorem supported_difference (hr : P.mulVecLin.range ≤ M.mulVecLin.range) (t : K) :
    (M - t • P).mulVecLin.range ≤ M.mulVecLin.range := by
  rintro _ ⟨x,rfl⟩
  rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.smul_mulVec]
  exact M.mulVecLin.range.sub_mem (LinearMap.mem_range_self _ _)
    (M.mulVecLin.range.smul_mem _ (hr (LinearMap.mem_range_self _ _)))

theorem left_factor (hm : M.IsHermitian) (hp : P.IsHermitian)
    (hr : P.mulVecLin.range ≤ M.mulVecLin.range) (t : K) :
    ∃ Q, Q * M = M - t • P := by
  obtain ⟨A,hA⟩ := support_lift hr
  have he : P * Aᴴ * M = P := by
    simpa only [Matrix.conjTranspose_mul,hp.eq,hm.eq,Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hA
  refine ⟨1 - t • (P * Aᴴ),?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,he]

end Pencils.Extreme
