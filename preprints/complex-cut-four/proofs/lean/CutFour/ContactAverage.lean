import CutFour.ShortModel
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Support and scalar bounds from a convex combination of phase projectors. -/

open scoped Matrix ComplexConjugate
open CutShort

namespace CutContact

noncomputable section

variable {n : ℕ}

/-- Unit paired vectors supported by the four-row block (or any number of pairs). -/
def supported (G : Matrix (I n) (I n) ℂ) : Set (I n → ℂ) :=
  {w | w ∈ LinearMap.range G.mulVecLin ∧
    ∃ (s : ℂ) (u : Fin n → ℂ), ‖s‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ w = phase s u}

variable {J : Type} [Fintype J]

theorem square_atom (R w : J → ℂ) :
    (R ⬝ᵥ Matrix.vecMulVec w (star w) *ᵥ star R).re = ‖R ⬝ᵥ w‖ ^ 2 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct,
    Matrix.star_dotProduct_star, smul_eq_mul, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem squares {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → J → ℂ)
    (G : Matrix J J ℂ) (hG : ∑ i, p i • Matrix.vecMulVec (w i) (star (w i)) = G)
    (R : J → ℂ) :
    ∑ i, p i * ‖R ⬝ᵥ w i‖ ^ 2 = (R ⬝ᵥ G *ᵥ star R).re := by
  rw [← hG, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul, square_atom]

/-- A positive-weight vector belongs to the range. Test any separating functional
on the mixture and use nonnegativity of all the resulting squares. -/
private theorem mem_range {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → J → ℂ)
    (G : Matrix J J ℂ) (hp : ∀ i, 0 ≤ p i)
    (hG : ∑ i, p i • Matrix.vecMulVec (w i) (star (w i)) = G)
    (i : ι) (hi : 0 < p i) : w i ∈ LinearMap.range G.mulVecLin := by
  classical
  by_contra h
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨R, rfl⟩ := (dotProductEquiv ℂ J).surjective L
  have hsum := squares p w G hG R
  have hz : R ⬝ᵥ G *ᵥ star R = 0 := hker (LinearMap.mem_range_self G.mulVecLin (star R))
  rw [hz, Complex.zero_re] at hsum
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _))).mp hsum i (Finset.mem_univ i)
  exact (mul_pos hi (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hL))).ne' hs

/-- A weighted mean lies between two observations with strictly positive weights. -/
private theorem bracket {ι : Type} [Fintype ι] {p f : ι → ℝ} {r : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hr : ∑ i, p i * f i = r) :
    (∃ i, 0 < p i ∧ f i ≤ r) ∧ (∃ i, 0 < p i ∧ r ≤ f i) := by
  let t := Finset.univ.filter fun i ↦ 0 < p i
  have ht : ∀ i ∈ t, 0 < p i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hs : ∑ i ∈ t, p i = 1 := by
    rw [← hn]
    exact Finset.sum_filter_of_ne (fun i _ hi ↦ (hp i).lt_of_ne' hi)
  have htne : t.Nonempty := by
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact ⟨i, hi⟩
  have hm : ∑ i ∈ t, p i * f i = ∑ i ∈ t, p i * r := by
    rw [← Finset.sum_mul, hs, one_mul, ← hr]
    exact Finset.sum_filter_of_ne (fun i _ hi ↦ (hp i).lt_of_ne' (left_ne_zero_of_mul hi))
  obtain ⟨i, hi, hi'⟩ := Finset.exists_le_of_sum_le htne hm.le
  obtain ⟨j, hj, hj'⟩ := Finset.exists_le_of_sum_le htne hm.ge
  exact ⟨⟨i, ht i hi, (mul_le_mul_iff_right₀ (ht i hi)).mp hi'⟩,
    ⟨j, ht j hj, (mul_le_mul_iff_right₀ (ht j hj)).mp hj'⟩⟩

/-- The graph functional attains values on each side of its mean square,
using only paired vectors in the range. -/
theorem mean_bounds (G : Matrix (I n) (I n) ℂ) (hc : G ∈ convexHull ℝ (atoms n))
    (R : I n → ℂ) :
    (∃ w ∈ supported G, ‖R ⬝ᵥ w‖ ^ 2 ≤ (R ⬝ᵥ G *ᵥ star R).re) ∧
    (∃ w ∈ supported G, (R ⬝ᵥ G *ᵥ star R).re ≤ ‖R ⬝ᵥ w‖ ^ 2) := by
  obtain ⟨ι, inst, p, z, hp, hn, hz, hG⟩ := mem_convexHull_iff_exists_fintype.mp hc
  choose s u hs hu he using hz
  let w (i : ι) := phase (s i) (u i)
  have h : ∑ i, p i • Matrix.vecMulVec (w i) (star (w i)) = G := by
    simpa only [he] using hG
  have hw : ∀ i, 0 < p i → w i ∈ supported G := fun i hi ↦
    ⟨mem_range p w G hp h i hi, s i, u i, hs i, hu i, rfl⟩
  obtain ⟨⟨i, hi, hle⟩, ⟨j, hj, hge⟩⟩ := bracket hp hn (squares p w G h R)
  exact ⟨⟨w i, hw i hi, hle⟩, ⟨w j, hw j hj, hge⟩⟩

end
end CutContact
