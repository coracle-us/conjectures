import Pencils.SubtractReal
import Pencils.SubtractCircle

/-! The range criterion itself is compatible with the Cayley change at every rank. -/
noncomputable section
namespace Pencils.Cayley
open Matrix
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J]

theorem extend_mem_iff (R : Matrix J J ℝ) (w : J → ℝ) :
    (fun i ↦ (w i : ℂ)) ∈ (extend R).mulVecLin.range ↔ w ∈ R.mulVecLin.range := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨fun i ↦ (y i).re,?_⟩
    funext i
    have he := congrArg Complex.re (congrFun hy i)
    simpa [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Complex.re_sum,extend_apply] using he
  · rintro ⟨y,rfl⟩
    refine ⟨fun i ↦ (y i : ℂ),?_⟩
    funext i
    simp [Matrix.mulVec,dotProduct,Complex.ofReal_sum,extend_apply]

theorem push_mem_iff [DecidableEq J] {P Q : Matrix J J ℂ} (h : Q * P = 1)
    (M : Matrix J J ℂ) (w : J → ℂ) :
    P *ᵥ w ∈ (push P M).mulVecLin.range ↔ w ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨Pᴴ *ᵥ y,?_⟩
    have he := congrArg (fun z ↦ Q *ᵥ z) hy
    simp only [Matrix.mulVecLin_apply,push_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
      h,Matrix.one_mul,Matrix.one_mulVec] at he
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
    exact he
  · rintro ⟨y,rfl⟩
    refine ⟨Qᴴ *ᵥ y,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,push_apply,Matrix.mulVec_mulVec,
      Matrix.mul_assoc,← Matrix.conjTranspose_mul,h,Matrix.conjTranspose_one,
      Matrix.mul_one,Matrix.mulVec_mulVec]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
  {R : Matrix (Grid m) (Grid m) ℝ}

theorem phase_mem_iff (R : Matrix (Grid m) (Grid m) ℝ) {u v : ι → ℝ}
    (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    evalPhase m (fun i ↦ ratio (u i) (v i)) ∈ (forward R).mulVecLin.range ↔
    evalReal m u v ∈ R.mulVecLin.range := by
  obtain ⟨P,hP⟩ := inverse m
  have he := push_mem_iff hP (extend R) (vector m u v)
  rw [projective m huv,Submodule.smul_mem_iff _ (weight_ne m huv)] at he
  exact he.trans (extend_mem_iff R (evalReal m u v))

theorem forward_range_iff : CircleInRange m (forward R) ↔ RealInRange m R := by
  constructor
  · rintro ⟨ζ,hz,hr⟩
    choose u v huv he using fun i ↦ lift_unit (hz i)
    refine ⟨u,v,huv,(phase_mem_iff R huv).mp ?_⟩
    rw [show (fun i ↦ ratio (u i) (v i)) = ζ from funext he]
    exact hr
  · rintro ⟨u,v,huv,hr⟩
    exact ⟨_,fun i ↦ unit_ratio (huv i),(phase_mem_iff R huv).mpr hr⟩

end Pencils.Cayley
