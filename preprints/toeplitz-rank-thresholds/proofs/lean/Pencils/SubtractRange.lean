import Pencils.SubtractRank

/-! Every term in a positive representation is in the column space. -/
noncomputable section
namespace Pencils.Reduction
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] {M : Matrix J J K}

theorem gram_range {n : ℕ} (A : Matrix J (Fin n) K) :
    (A * Aᴴ).mulVecLin.range = A.mulVecLin.range := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (rank_self_mul_conjTranspose A).ge
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem term_in_range {n : ℕ} {a : Fin n → ℝ} {f : Fin n → J → K}
    (ha : ∀ t, 0 < a t)
    (he : ∀ x y, M x y = ∑ t, (a t : K) * f t x * star (f t y)) (t : Fin n) :
    f t ∈ M.mulVecLin.range := by
  let A : Matrix J (Fin n) K := Matrix.of fun i s ↦ (Real.sqrt (a s) : K) * f s i
  have hM : M = A * Aᴴ := by
    ext x y
    rw [he,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (Real.sqrt (a s) : K)^2 = (a s : K) := by
      rw [← RCLike.ofReal_pow,Real.sq_sqrt (ha s).le]
    simp only [A,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul,
      RCLike.star_def,RCLike.conj_ofReal]
    rw [← hs]
    ring
  rw [hM,gram_range,Matrix.range_mulVecLin]
  have hm : (Real.sqrt (a t) : K) • f t ∈ Submodule.span K (Set.range A.col) :=
    Submodule.subset_span ⟨t,rfl⟩
  exact (Submodule.smul_mem_iff _ (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha t)).ne')).mp hm

theorem exists_in_range {n : ℕ} {a : Fin n → ℝ} {f : Fin n → J → K}
    (ha : ∀ t, 0 < a t)
    (he : ∀ x y, M x y = ∑ t, (a t : K) * f t x * star (f t y)) (hr : M.rank ≠ 0) :
    ∃ t, f t ≠ 0 ∧ f t ∈ M.mulVecLin.range := by
  by_cases hz : ∀ t, f t = 0
  · have hM : M = 0 := by
      ext x y
      simp [he,hz]
    exact (hr (hM ▸ Matrix.rank_zero)).elim
  push Not at hz
  obtain ⟨t,ht⟩ := hz
  exact ⟨t,ht,term_in_range ha he t⟩

theorem zero_of_rank_zero (hr : M.rank = 0) : M = 0 := by
  rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at hr
  ext i j
  have hm : M.col j ∈ Submodule.span K (Set.range M.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [hr,Submodule.mem_bot] at hm
  exact congrFun hm i

end Pencils.Reduction
