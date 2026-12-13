import Pencils.NonSOS

/-! Binary multiforms and finite sums of squares with a prescribed
multidegree in every pair of variables. -/
noncomputable section
namespace Pencils
open Matrix Exposure
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def binaryValue (m : ι → ℕ) (H : Matrix (Grid m) (Grid m) ℝ) (u v : ι → ℝ) : ℝ :=
  pairing H (vecMulVec (evalReal m u v) (evalReal m u v))

def BinaryGram (m : ι → ℕ) (f : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∃ H : Matrix (Grid m) (Grid m) ℝ, H.PosSemidef ∧
    ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) → f u v = binaryValue m H u v

def BinarySOS (m : ι → ℕ) (f : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Grid m → ℝ), ∀ u v, (∀ i, u i ≠ 0 ∨ v i ≠ 0) →
    f u v = ∑ t, (∑ x, C t x * evalReal m u v x)^2

namespace RealNonSOS

variable {m : ι → ℕ} {f : (ι → ℝ) → (ι → ℝ) → ℝ}

theorem expansion (H : Matrix (Grid m) (Grid m) ℝ) (u v : ι → ℝ) :
    binaryValue m H u v = ∑ x, ∑ y, H x y * evalReal m u v x * evalReal m u v y := by
  change (H * vecMulVec (evalReal m u v) (evalReal m u v)).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,mul_assoc,
    mul_comm (evalReal m u v _) (evalReal m u v _)]

omit [DecidableEq ι] in
theorem scaled_eval (m : ι → ℕ) (u v r : ι → ℝ) (x : Grid m) :
    evalReal m (r * u) (r * v) x = (∏ i, r i ^ m i) * evalReal m u v x := by
  simp only [evalReal,← Finset.prod_mul_distrib,Pi.mul_apply,mul_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (show (x i).val ≤ m i by omega)]

theorem scaled (H : Matrix (Grid m) (Grid m) ℝ) (u v r : ι → ℝ) :
    binaryValue m H (r * u) (r * v) = (∏ i, r i ^ (2*m i)) * binaryValue m H u v := by
  have he : (∏ i, r i ^ (2*m i)) = (∏ i, r i ^ m i)^2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, pow_mul]
  rw [he,expansion,expansion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [scaled_eval,scaled_eval]; ring

theorem rectangular_gram {J L : Type} [Fintype J] [Fintype L]
    (C : Matrix L J ℝ) (w : J → ℝ) :
    pairing (Cᴴ * C) (vecMulVec w w) = ∑ t, ((C *ᵥ w) t) ^ 2 := by
  change (Cᴴ * C * vecMulVec w w).trace = _
  rw [← Matrix.trace_mul_cycle C (vecMulVec w w) Cᴴ,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,Matrix.trace_vecMulVec]
  simp only [star_trivial,dotProduct,sq]

theorem gram_iff_sos : BinaryGram m f ↔ BinarySOS m f := by
  constructor
  · rintro ⟨H,hp,he⟩
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    let e := (Fintype.equivFin (Grid m)).symm
    refine ⟨_,fun t ↦ B (e t),?_⟩
    intro u v huv
    rw [he u v huv,binaryValue,hB,rectangular_gram]
    exact (e.sum_comp (fun i ↦ ((B *ᵥ evalReal m u v) i)^2)).symm
  · rintro ⟨n,c,he⟩
    let C : Matrix (Fin n) (Grid m) ℝ := Matrix.of c
    refine ⟨Cᴴ * C,Matrix.posSemidef_conjTranspose_mul_self C,?_⟩
    intro u v huv
    rw [he u v huv,binaryValue,rectangular_gram]
    rfl

end RealNonSOS
end Pencils
