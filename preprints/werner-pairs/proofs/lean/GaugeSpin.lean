import GaugeData
import Mathlib.Tactic.Module

/-! # The two physical projectors of a unit Bloch spin -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell.Gauge

theorem spin_matrix (v : Fin 3 → ℝ) :
    spin v = !![(v 2:ℂ), (v 0:ℂ) - v 1*Complex.I;
      (v 0:ℂ) + v 1*Complex.I,-(v 2:ℂ)] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [spin,Fin.sum_univ_three,sigma,X,Y,Z,Complex.real_smul,sub_eq_add_neg]

theorem spin_hermitian (v : Fin 3 → ℝ) : (spin v).IsHermitian := by
  rw [spin_matrix]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sub_eq_add_neg]

theorem spin_square (v : Fin 3 → ℝ) :
    spin v * spin v = (∑ a, v a ^ 2) • (1 : Small) := by
  rw [spin_matrix,Fin.sum_univ_three]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,Complex.mul_re,Complex.mul_im,sq]
    <;> ring

def eps : Fin 2 → ℝ := ![1,-1]
def projector (v : Fin 3 → ℝ) (s : Fin 2) : Small :=
  (1/2:ℝ) • (1 + eps s • spin v)

theorem eps_square (s : Fin 2) : eps s * eps s = 1 := by fin_cases s <;> norm_num [eps]

theorem projector_psd {v : Fin 3 → ℝ} (hv : ∑ a, v a ^ 2 = 1) (s : Fin 2) :
    (projector v s).PosSemidef := by
  let T := eps s • spin v
  have ht : T.IsHermitian := (spin_hermitian v).smul (show IsSelfAdjoint (eps s) from rfl)
  have ht' : T*T = 1 := by
    rw [show T = eps s • spin v from rfl,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      eps_square,spin_square,hv,one_smul,one_smul]
  have he : (1/4:ℝ) • ((1+T)ᴴ * (1+T)) = projector v s := by
    rw [conjTranspose_add,conjTranspose_one,ht.eq,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,ht']
    change _ = (1/2:ℝ) • (1+T)
    module
  rw [← he]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0:ℝ) ≤ 1/4)

theorem projector_sum (v : Fin 3 → ℝ) : ∑ s, projector v s = 1 := by
  rw [Fin.sum_univ_two]
  simp only [projector,show eps 0 = 1 from rfl,show eps 1 = -1 from rfl]
  module

theorem projector_difference (v : Fin 3 → ℝ) :
    ∑ s, eps s • projector v s = spin v := by
  rw [Fin.sum_univ_two]
  simp only [projector,show eps 0 = 1 from rfl,show eps 1 = -1 from rfl]
  module

theorem spin_axis (a : Fin 3) : spin (Pi.single a 1) = sigma a := by
  simp [spin,Pi.single_apply,ite_smul]

end Bell.Gauge
