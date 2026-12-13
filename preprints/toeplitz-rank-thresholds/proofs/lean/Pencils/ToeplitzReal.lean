import Pencils.ToeplitzModel

/-! A complex positive Hankel matrix is real. Real scalar extension preserves its rank. -/
noncomputable section
namespace Pencils.Cayley
open Matrix
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] [DecidableEq J]

def extend (A : Matrix J J ℝ) : Matrix J J ℂ := A.map Complex.ofReal

omit [Fintype J] [DecidableEq J] in
theorem extend_apply (A : Matrix J J ℝ) (i j : J) : extend A i j = (A i j : ℂ) := rfl

theorem unit_rank {K : Type} [Field K] (V M U : Matrix J J K) (hv : IsUnit V) (hu : IsUnit U) :
    (V * M * U).rank = M.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det U _ ((isUnit_iff_isUnit_det _).mp hu),
    Matrix.rank_mul_eq_right_of_isUnit_det V _ ((isUnit_iff_isUnit_det _).mp hv)]

theorem diagonal_rank (x : J → ℝ) : (extend (diagonal x)).rank = (diagonal x).rank := by
  classical
  rw [extend,diagonal_map Complex.ofReal_zero,rank_diagonal,rank_diagonal]
  simp

theorem extend_rank (M : Matrix J J ℝ) : (extend M).rank = M.rank := by
  let f : Matrix J J ℝ →+* Matrix J J ℂ := Complex.ofRealHom.mapMatrix
  obtain ⟨V,U,e,hv,hu,he⟩ := Matrix.exists_rank_normal_form M
  change (f M).rank = _
  rw [← unit_rank (f V) (f M) (f U) (hv.map f) (hu.map f),← map_mul,← map_mul,
    ← unit_rank V M U hv hu,he,← diagonal_one,← diagonal_zero,fromBlocks_diagonal,
    submatrix_diagonal_equiv]
  exact diagonal_rank _

omit [DecidableEq J] in
theorem real_quadratic (M : Matrix J J ℝ) (x : J → ℝ) :
    let z := fun i ↦ (x i : ℂ)
    star z ⬝ᵥ extend M *ᵥ z = ((star x ⬝ᵥ M *ᵥ x : ℝ) : ℂ) := by
  simp [dotProduct,mulVec,extend_apply,Complex.ofReal_sum]

omit [DecidableEq J] in
theorem real_psd (M : Matrix J J ℝ) (h : (extend M).PosSemidef) : M.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j
    have hh := h.isHermitian.apply i j
    simpa [extend_apply] using hh
  · intro x
    have hx := h.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℂ))
    rw [real_quadratic] at hx
    exact_mod_cast hx

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

def ComplexHankel (m : ι → ℕ) (M : Matrix (Grid m) (Grid m) ℂ) : Prop :=
  ∀ x y z w : Grid m, (∀ i, (x i).val + (y i).val = (z i).val + (w i).val) →
    M x y = M z w

theorem real_form {M : Matrix (Grid m) (Grid m) ℂ} (h : ComplexHankel m M) (hp : M.PosSemidef) :
    ∃ R : Matrix (Grid m) (Grid m) ℝ, extend R = M ∧ R.PosSemidef ∧ MatrixHankel m R ∧ R.rank = M.rank := by
  let R := M.map Complex.re
  have he : extend R = M := by
    ext i j
    have hh := hp.isHermitian.apply i j
    rw [h j i i j (fun k ↦ add_comm _ _)] at hh
    have hi := congrArg Complex.im hh
    simp only [Complex.star_def,Complex.conj_im] at hi
    change ((M i j).re : ℂ) = M i j
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  exact ⟨R,he,real_psd R (he.symm ▸ hp),fun x y z w hs ↦ congrArg Complex.re (h x y z w hs),
    (extend_rank R).symm.trans (congrArg Matrix.rank he)⟩

end Pencils.Cayley
