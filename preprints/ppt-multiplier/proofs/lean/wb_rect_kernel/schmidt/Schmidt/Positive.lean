import Schmidt.Line
import Mathlib.Analysis.Matrix.Order

/-!
# Positive tests from swap eigenspaces

The antisymmetric test on M ⊗ M bounds the squared Frobenius norm
of a state. A symmetric/antisymmetric test on the two-pair operator
gives the sharp necessary inequality for PPT on the line.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Schmidt
open Matrix Finset
open scoped ComplexOrder Kronecker

variable {I J : Type} [Fintype I]

theorem positive_test {W X : Sq I} {c : ℝ} (hc : 0 < c) (hw : Wᴴ = W)
    (hs : W * W = (c:ℂ) • W) (hx : X.PosSemidef) : 0 ≤ (W * X).trace.re := by
  have hp := (hx.mul_mul_conjTranspose_same W).trace_nonneg
  rw [trace_mul_cycle,hw,hs,Matrix.smul_mul,trace_smul,smul_eq_mul] at hp
  have he := (Complex.nonneg_iff.mp hp).1
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero] at he
  exact nonneg_of_mul_nonneg_right he hc

variable [DecidableEq I]

theorem flip_trace_product (X Y : Sq I) :
    (flipOp I * (X ⊗ₖ Y)).trace = (X * Y).trace := by
  simp only [flipOp,trace,Fintype.sum_prod_type,diag_apply,perm_left,Equiv.prodComm_apply]
  simp only [mul_apply]
  exact sum_comm

theorem antisym_square :
    ((1 : Op I) - flipOp I) * (1 - flipOp I) = (2:ℂ) • (1 - flipOp I) := by
  rw [sub_mul,one_mul,mul_sub,mul_one,flip_square,two_smul]
  abel

theorem sym_square :
    ((1 : Op I) + flipOp I) * (1 + flipOp I) = (2:ℂ) • (1 + flipOp I) := by
  rw [add_mul,one_mul,mul_add,mul_one,flip_square,two_smul]
  abel

theorem state_energy {M : Sq I} (hp : M.PosSemidef) (ht : M.trace = 1) : energy M ≤ 1 := by
  have hh : ((1 : Op I) - flipOp I)ᴴ = 1 - flipOp I := by
    rw [conjTranspose_sub,conjTranspose_one,flip_adjoint]
  have he := positive_test (show (0:ℝ) < 2 by norm_num) hh (by
    rw [Complex.ofReal_ofNat,antisym_square]) (hp.kronecker hp)
  rw [sub_mul,one_mul,trace_sub,trace_kronecker,flip_trace_product,ht,one_mul,
    Complex.sub_re,Complex.one_re] at he
  rw [energy,hp.isHermitian.eq]
  exact sub_nonneg.mp he

variable [Fintype J] [DecidableEq J]

def mixedSector (I J : Type) [DecidableEq I] [DecidableEq J] : Op (I × J) :=
  box (1 + flipOp I) (1 - flipOp J)

omit [Fintype I] [Fintype J] in
theorem mixed_adjoint : (mixedSector I J)ᴴ = mixedSector I J := by
  rw [mixedSector,box_adjoint,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
    conjTranspose_one,flip_adjoint,flip_adjoint]

theorem mixed_square : mixedSector I J * mixedSector I J = (4:ℂ) • mixedSector I J := by
  rw [mixedSector,box_mul,sym_square,antisym_square,box_left_scale,box_right_scale,smul_smul]
  norm_num

omit [Fintype I] [Fintype J] in
theorem mixed_formula :
    mixedSector I J = (1 + swapA I J) - (swapB I J + swapAB I J) := by
  have he (A : Op I) (B C : Op J) : box A (B-C) = box A B - box A C := by
    apply join_ext
    intro x z y w
    rw [box_apply,Matrix.sub_apply,Matrix.sub_apply,box_apply,box_apply,mul_sub]
  rw [mixedSector,he,box_left_add,box_left_add,box_one,swapA,swapB,swapAB]

theorem Moments.positive_inequality {X : Op (I × J)} {t u v w : ℝ}
    (h : Moments X t u v w) (hp : X.PosSemidef) : 0 ≤ t+u-(v+w) := by
  have he := positive_test (show (0:ℝ) < 4 by norm_num)
    (mixed_adjoint (I := I) (J := J)) (by rw [Complex.ofReal_ofNat,mixed_square]) hp
  rw [mixed_formula,sub_mul,add_mul,add_mul,one_mul,trace_sub,trace_add,trace_add,
    h.tr,h.first,h.second,h.both] at he
  simpa using he

end Schmidt
