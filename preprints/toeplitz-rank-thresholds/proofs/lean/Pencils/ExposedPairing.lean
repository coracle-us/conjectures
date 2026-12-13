import Pencils.Extreme

/-! Real trace pairings on Hermitian cones and their Gram sums of squares. -/
noncomputable section
namespace Pencils.Exposure
open Matrix
open scoped ComplexOrder MatrixOrder

variable {K J : Type} [RCLike K] [Fintype J]

def pairing (W : Matrix J J K) : Matrix J J K →ₗ[ℝ] ℝ where
  toFun P := RCLike.re (W * P).trace
  map_add' A B := by rw [Matrix.mul_add,Matrix.trace_add,map_add]
  map_smul' c P := by
    rw [Matrix.mul_smul,Matrix.trace_smul,RCLike.real_smul_eq_coe_mul,
      RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,zero_mul,sub_zero]
    rfl

theorem pairing_apply (W P : Matrix J J K) : pairing W P = RCLike.re (W * P).trace := rfl

theorem pairing_gram (Q P : Matrix J J K) :
    pairing (Qᴴ * Q) P = RCLike.re (Q * P * Qᴴ).trace := by
  rw [pairing_apply,Matrix.trace_mul_cycle Q P Qᴴ]

theorem pairing_nonneg (Q : Matrix J J K) {P : Matrix J J K} (hp : P.PosSemidef) :
    0 ≤ pairing (Qᴴ * Q) P := by
  rw [pairing_gram]
  exact (RCLike.nonneg_iff.mp (hp.mul_mul_conjTranspose_same Q).trace_nonneg).1

theorem pairing_outer (Q : Matrix J J K) (w : J → K) :
    pairing (Qᴴ * Q) (vecMulVec w (star w)) = ∑ i, ‖(Q *ᵥ w) i‖ ^ 2 := by
  rw [pairing_gram,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,
    star_star,Matrix.trace_vecMulVec,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply,RCLike.star_def,RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem pairing_outer_zero (Q : Matrix J J K) (w : J → K) :
    pairing (Qᴴ * Q) (vecMulVec w (star w)) = 0 ↔ Q *ᵥ w = 0 := by
  rw [pairing_outer,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

variable [DecidableEq J]

theorem pairing_zero (Q : Matrix J J K) {P : Matrix J J K} (hp : P.PosSemidef) :
    pairing (Qᴴ * Q) P = 0 ↔ Q * P = 0 := by
  rw [pairing_gram]
  constructor
  · intro he
    have him := (RCLike.nonneg_iff.mp (hp.mul_mul_conjTranspose_same Q).trace_nonneg).2
    have hz : (Q * P * Qᴴ).trace = 0 := RCLike.ext (by rw [map_zero,he]) (by rw [map_zero,him])
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    have hb : B * Qᴴ = 0 := by
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      simpa only [hB,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using hz
    have hb' : Q * Bᴴ = 0 := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hb
    rw [hB,← Matrix.mul_assoc,hb',Matrix.zero_mul]
  · intro he
    rw [he,Matrix.zero_mul,Matrix.trace_zero,map_zero]

end Pencils.Exposure
