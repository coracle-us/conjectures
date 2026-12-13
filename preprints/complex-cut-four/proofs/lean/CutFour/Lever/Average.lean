import CutFour.Lever.Rank

/-!
## Positive atomic representations

The square-root-weighted rectangular factor proves support. The trace of a
projection proves the cost average without requiring a nonsingular matrix.
-/

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace CutLever

variable {ι K : Type*} [Fintype ι] [Fintype K]

noncomputable def factor (w : K → ℝ) (v : K → ι → ℂ) : Matrix ι K ℂ :=
  Matrix.of fun i k => (↑(Real.sqrt (w k)) : ℂ) * v k i

omit [Fintype ι] in
lemma factor_eq (C : Matrix ι ι ℂ) (w : K → ℝ) (v : K → ι → ℂ)
    (hw : ∀ k, 0 < w k)
    (hsum : C = ∑ k, w k • vecMulVec (v k) (star (v k))) :
    factor w v * (factor w v)ᴴ = C := by
  ext i j
  rw [hsum, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [factor, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, Complex.star_def,
    map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hw k).le]

theorem atom_psd (C : Matrix ι ι ℂ) (w : K → ℝ) (v : K → ι → ℂ)
    (hw : ∀ k, 0 < w k)
    (hsum : C = ∑ k, w k • vecMulVec (v k) (star (v k))) : C.PosSemidef := by
  rw [← factor_eq C w v hw hsum]
  exact posSemidef_self_mul_conjTranspose _

theorem atom_mem (C : Matrix ι ι ℂ) (w : K → ℝ) (v : K → ι → ℂ)
    (hw : ∀ k, 0 < w k)
    (hsum : C = ∑ k, w k • vecMulVec (v k) (star (v k))) (k : K) :
    ∃ y, C *ᵥ y = v k := by
  classical
  let A := factor w v
  have he : A * Aᴴ = C := factor_eq C w v hw hsum
  have hr : LinearMap.range C.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [← he]
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    exact (rank_self_mul_conjTranspose A).symm.le
  change v k ∈ LinearMap.range C.mulVecLin
  rw [hr]
  let s : ℂ := ↑(Real.sqrt (w k))
  have hne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw k)).ne'
  have hm : s • v k ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single k 1, ?_⟩
    rw [mulVecLin_apply, mulVec_single_one]
    rfl
  have h := (LinearMap.range A.mulVecLin).smul_mem s⁻¹ hm
  rwa [inv_smul_smul₀ hne] at h

variable [DecidableEq ι]

theorem cost_sum (C : Matrix ι ι ℂ) (w : K → ℝ) (v : K → ι → ℂ)
    (_hw : ∀ k, 0 < w k)
    (hsum : C = ∑ k, w k • vecMulVec (v k) (star (v k))) :
    ∑ k, w k * cost C (v k) = (C.rank : ℝ) := by
  have ht := trace_solver C (solver C) (solver_apply C)
  have h : (solver C * (∑ k, w k • vecMulVec (v k) (star (v k)))).trace =
      (C.rank : ℂ) := by rw [← hsum, ht]
  rw [Matrix.mul_sum, Matrix.trace_sum] at h
  have hr := congrArg Complex.re h
  rw [Complex.re_sum, Complex.natCast_re] at hr
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) hr
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, Complex.smul_re, smul_eq_mul, cost]

end CutLever
