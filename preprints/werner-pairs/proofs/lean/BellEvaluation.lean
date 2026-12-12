import BellVectors

/-! # Multilinear evaluation of the primal and dual Pauli tensors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

variable {g h : ℕ}

theorem W_eval_pair (u : Fin g → Vec) (v : Fin h → Vec) :
    (∑ a : Word g, ∑ b : Word h, (monomial u a * monomial v b) • W (wordCoord a) (wordCoord b)) =
      W (arcCoord u) (arcCoord v) := by
  unfold W
  rw [arcCoord_eval u,arcCoord_eval v]
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,mul_F,Prod.swap_prod_mk,kronecker_apply,
    Complex.real_smul,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def halfPart : Op →ₗ[ℝ] Op where
  toFun T := (1/2:ℂ) • (T + Tᴴ)
  map_add' S T := by
    rw [conjTranspose_add]
    module
  map_smul' r T := by
    change (1/2:ℂ) • (r • T + (r • T)ᴴ) = r • _
    rw [conjTranspose_smul,star_trivial,← smul_add,smul_comm]

def pairPart : Op →ₗ[ℝ] Op where
  toFun T := T + Tᴴ - (T.trace/2) • (1:Op)
  map_add' S T := by
    rw [conjTranspose_add,trace_add,add_div,add_smul]
    abel
  map_smul' r T := by
    change r • T + (r • T)ᴴ - ((r • T).trace/2) • (1:Op) = r • _
    rw [conjTranspose_smul,star_trivial,trace_smul,smul_div_assoc,smul_assoc]
    simp [smul_sub,smul_add]

theorem halfPart_W (s t : Coord) : halfPart (W s t) = C s t :=
  (C_hermitian_part s t).symm

theorem pairPart_W (s t : Coord) : pairPart (W s t) = B s t := by
  change W s t + (W s t)ᴴ - ((W s t).trace/2) • (1:Op) = _
  have h : (W s t).trace/2 = delta s t := by rw [W,swap_trace,delta]
  rw [expansion,h,add_sub_cancel_right]

theorem C_eval_pair (u : Fin g → Vec) (v : Fin h → Vec) :
    (∑ a : Word g, ∑ b : Word h, (monomial u a * monomial v b) • C (wordCoord a) (wordCoord b)) =
      C (arcCoord u) (arcCoord v) := by
  have he := congrArg halfPart (W_eval_pair u v)
  simpa only [map_sum,map_smul,halfPart_W] using he

theorem B_eval_pair (u : Fin g → Vec) (v : Fin h → Vec) :
    (∑ a : Word g, ∑ b : Word h, (monomial u a * monomial v b) • B (wordCoord a) (wordCoord b)) =
      B (arcCoord u) (arcCoord v) := by
  have he := congrArg pairPart (W_eval_pair u v)
  simpa only [map_sum,map_smul,pairPart_W] using he

end Bell

#print axioms Bell.W_eval_pair
#print axioms Bell.halfPart_W
#print axioms Bell.pairPart_W
#print axioms Bell.C_eval_pair
#print axioms Bell.B_eval_pair
