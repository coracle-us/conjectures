import Pencils.ToeplitzSpan
import Pencils.ToeplitzBinary

/-! Homogeneous Cayley coordinates, including the point with phase −1. -/
noncomputable section
namespace Pencils.Cayley
open Matrix Finset Complex
open scoped ComplexConjugate

def point (u v : ℝ) : ℂ := u + v * I

def ratio (u v : ℝ) := point u v / conj (point u v)

theorem point_ne {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : point u v ≠ 0 := by
  intro he
  have hu := congrArg Complex.re he
  have hv := congrArg Complex.im he
  simp [point] at hu hv
  exact h.elim (fun h ↦ h hu) (fun h ↦ h hv)

theorem unit_ratio {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : ‖ratio u v‖ = 1 := by
  rw [ratio,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (point_ne h))]

theorem ratio_of_pair (z : ℂ) : point z.re z.im = z := Complex.re_add_im z

theorem lift_unit {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ratio u v = z := by
  by_cases he : 1+z = 0
  · have hz' : z = -1 := eq_neg_of_add_eq_zero_right he
    refine ⟨0,1,Or.inr one_ne_zero,?_⟩
    rw [ratio,hz']
    simp [point,Complex.I_ne_zero]
  · refine ⟨(1+z).re,(1+z).im,?_,?_⟩
    · by_contra! h
      exact he (Complex.ext h.1 h.2)
    rw [ratio,ratio_of_pair,div_eq_iff ((map_ne_zero (starRingEnd ℂ)).mpr he),map_add,map_one,mul_add,mul_one,
      unit_cancel hz,add_comm]

theorem factor (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) (d : ℕ) (p : Fin (d+1)) :
    ((u:ℂ) - v*I) ^ (d-p.val) * ((u:ℂ) + v*I) ^ p.val =
      conj (point u v) ^ d * ratio u v ^ p.val := by
  have h₁ : conj (point u v) = (u:ℂ) - v*I := by
    simp [point,sub_eq_add_neg]
  rw [← h₁]
  change _ * point u v ^ p.val = _
  rw [ratio,div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (by simpa using point_ne h :
    conj (point u v) ≠ 0)),mul_right_comm,← pow_add,Nat.sub_add_cancel (show p.val ≤ d by omega)]

variable {ι : Type} [Fintype ι]

def vector (m : ι → ℕ) (u v : ι → ℝ) (x : Grid m) : ℂ := evalReal m u v x

def weight (m : ι → ℕ) (u v : ι → ℝ) : ℂ := ∏ i, conj (point (u i) (v i)) ^ m i

theorem weight_ne (m : ι → ℕ) {u v : ι → ℝ} (h : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    weight m u v ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
  simpa using point_ne (h i)

def coeff (d : ℕ) (p : Fin (d+1)) := (coefficients d p).choose

def change (m : ι → ℕ) : Mat m :=
  Matrix.of fun x y ↦ ∏ i, coeff (m i) (x i) (y i)

variable [DecidableEq ι]

theorem transform (m : ι → ℕ) (u v : ι → ℝ) (x : Grid m) :
    (change m *ᵥ vector m u v) x =
      ∏ i, ((u i : ℂ) - v i*I) ^ (m i-(x i).val) * ((u i : ℂ) + v i*I) ^ (x i).val := by
  let f (i : ι) (q : Fin (m i+1)) :=
    coeff (m i) (x i) q * ((u i : ℂ) ^ (m i-q.val) * (v i : ℂ) ^ q.val)
  have hc (i : ι) : ∑ q, f i q =
      ((u i : ℂ) - v i*I) ^ (m i-(x i).val) * ((u i : ℂ) + v i*I) ^ (x i).val :=
    (coefficients (m i) (x i)).choose_spec _ _
  simp_rw [← hc]
  rw [Fintype.prod_sum]
  simp only [Matrix.mulVec,dotProduct,change,Matrix.of_apply,vector,evalReal,
    Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_pow,f,prod_mul_distrib]

theorem projective (m : ι → ℕ) {u v : ι → ℝ} (h : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    change m *ᵥ vector m u v = weight m u v • evalPhase m (fun i ↦ ratio (u i) (v i)) := by
  funext x
  rw [transform,Pi.smul_apply,smul_eq_mul,weight,evalPhase,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ factor _ _ (h i) _ _

end Pencils.Cayley
