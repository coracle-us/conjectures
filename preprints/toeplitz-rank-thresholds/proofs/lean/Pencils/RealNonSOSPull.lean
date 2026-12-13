import Pencils.RealNonSOSDual

/-! Pull a Hermitian trigonometric form back to a real symmetric multiform
while preserving the matrix pairing and projective positivity. -/
noncomputable section
namespace Pencils.RealNonSOS
open Matrix Exposure Cayley
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J]

theorem re_pairing (H : Matrix J J ℂ) (R : Matrix J J ℝ) :
    pairing (H.map Complex.re) R = pairing H (extend R) := by
  change ((H.map Complex.re) * R).trace = (H * extend R).trace.re
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,extend_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

def pull (m : ι → ℕ) (H : Mat m) : Matrix (Grid m) (Grid m) ℝ :=
  ((change m)ᴴ * H * change m).map Complex.re

theorem pull_pairing (H : Mat m) (R : Matrix (Grid m) (Grid m) ℝ) :
    pairing (pull m H) R = pairing H (forward R) := by
  rw [pull,re_pairing,forward,push_apply,pairing_apply,pairing_apply]
  apply congrArg RCLike.re
  calc
    _ = ((change m)ᴴ * (H * (change m * extend R))).trace := by simp only [Matrix.mul_assoc]
    _ = (H * (change m * extend R) * (change m)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem pull_hermitian {H : Mat m} (hh : H.IsHermitian) : (pull m H).IsHermitian := by
  have he : ((change m)ᴴ * H * change m)ᴴ = (change m)ᴴ * H * change m := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hh.eq,Matrix.mul_assoc]
  unfold pull
  rw [Matrix.IsHermitian,← Matrix.conjTranspose_map Complex.re (fun z ↦ by simp),he]

omit [DecidableEq ι] in
theorem weight_norm (m : ι → ℕ) (u v : ι → ℝ) :
    Complex.normSq (weight m u v) = ∏ i, (u i ^ 2 + v i ^ 2) ^ m i := by
  simp only [weight,map_prod,map_pow,Complex.normSq_conj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Complex.normSq_apply,point,sq]

theorem pull_value (H : Mat m) {u v : ι → ℝ} (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    binaryValue m (pull m H) u v = (∏ i, (u i ^ 2 + v i ^ 2) ^ m i) *
      pairing H (outer (evalPhase m (fun i ↦ ratio (u i) (v i)))) := by
  rw [binaryValue,pull_pairing,forward,extended_outer,push_real_atom m huv,
    pairing_apply,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,weight_norm]
  change (_ * _ : ℂ).re = _ * (_ : ℂ).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

omit [DecidableEq ι] in
theorem radius_positive (m : ι → ℕ) {u v : ι → ℝ} (huv : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    0 < ∏ i, (u i ^ 2 + v i ^ 2) ^ m i := by
  rw [← weight_norm]
  exact Complex.normSq_pos.mpr (weight_ne m huv)

end Pencils.RealNonSOS
