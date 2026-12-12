import BellDiagonal
import BellDistinct
import BellMixed

/-! # The complete four-by-four basis classification -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem classified (i j : Fin 4) {z : ℝ} (hz : 0 < z) :
    Certified (block i j) (test i j) (A i j z) (pValue i j z) (qValue i j z) (payout i j) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact diagonal_certified _ _
    | succ b => exact mixed_certified (a:=b) (Or.inl ⟨rfl,rfl⟩) hz
  | succ a =>
    cases j using Fin.cases with
    | zero => exact mixed_certified (a:=a) (Or.inr ⟨rfl,rfl⟩) hz
    | succ b =>
      by_cases h : a = b
      · subst b
        exact diagonal_certified _ _
      · exact axis_certified h z

theorem primal_dual (i j : Fin 4) {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    (A i j z + B (basis i) (basis j)).PosSemidef ∧
    (A i j z - B (basis i) (basis j)).PosSemidef ∧
    (A i j z * P).trace = (pValue i j z:ℂ) ∧
    (A i j z * Q).trace / 3 = (qValue i j z:ℂ) ∧
    (B (basis i) (basis j) * R x y * C (basis i) (basis j) * R x y).trace =
      (payout i j x y:ℂ) := by
  obtain ⟨hp,hm,he,hf,hg⟩ := classified i j hz
  exact ⟨hp,hm,he,hf,hg x y⟩

theorem A_positive (i j : Fin 4) {z : ℝ} (hz : 0 < z) : (A i j z).PosSemidef := by
  obtain ⟨hp,hm,_⟩ := classified i j hz
  have hn : (0:ℂ) ≤ 1/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl]
    exact real_nonneg (by norm_num)
  convert (hp.add hm).smul hn using 1
  module

end Bell

#print axioms Bell.classified
#print axioms Bell.primal_dual
#print axioms Bell.A_positive
