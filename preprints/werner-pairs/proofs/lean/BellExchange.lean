import BellWalk
import BellMixedGram

/-! # A single nonidentity quaternion sends the singlet sector into the triplet sector -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

def Mixed (i j : Fin 4) (a : Fin 3) : Prop :=
  i = 0 ∧ j = a.succ ∨ i = a.succ ∧ j = 0

variable {i j : Fin 4} {a : Fin 3}

theorem mixed_ne (h : Mixed i j a) : i ≠ j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (Fin.succ_ne_zero a).symm
  · exact Fin.succ_ne_zero a

theorem mixed_zero (h : Mixed i j a) : i = 0 ∨ j = 0 := by
  rcases h with h|h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem mixed_walk_square (h : Mixed i j a) : walk i j * walk i j = -(D a) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mixed_square_left _
  · exact mixed_square_right _

theorem mixed_block_square (h : Mixed i j a) : (block i j)^2 = (2:ℂ) • (1 - D a) := by
  have he : (-D a)ᴴ = -(D a) := by rw [conjTranspose_neg,D_adj]
  rw [block_square (mixed_ne h) (mixed_walk_square h) he,sub_eq_add_neg]

theorem mixed_skew (h : Mixed i j a) :
    (U (basis i) ⊗ₖ U (basis j))ᴴ = -(U (basis i) ⊗ₖ U (basis j)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [U_zero,U_succ,kronecker_smul,conjTranspose_smul,conjTranspose_kronecker,
      conjTranspose_one,sigma_adj,Complex.star_def,Complex.conj_I,neg_smul]
  · rw [U_zero,U_succ,smul_kronecker,conjTranspose_smul,conjTranspose_kronecker,
      conjTranspose_one,sigma_adj,Complex.star_def,Complex.conj_I,neg_smul]

theorem mixed_block_swap (h : Mixed i j a) : F * block i j * F = -(block i j) := by
  have he : F * walk i j * F = -(walk i j)ᴴ := by
    rw [walk,W,Matrix.mul_assoc,Matrix.mul_assoc _ F F,F_sq,Matrix.mul_one,conjTranspose_mul,
      F_adj,mixed_skew h,Matrix.mul_neg,neg_neg]
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,F_adj,← Matrix.mul_assoc,conjTranspose_neg,
    conjTranspose_conjTranspose] at hh
  rw [block_distinct (mixed_ne h),Matrix.mul_add,Matrix.add_mul,he,hh,neg_add_rev]

theorem mixed_exchange (h : Mixed i j a) : block i j * P = Q * block i j := by
  have he : F * block i j = -(block i j * F) := by
    rw [← Matrix.neg_mul,← mixed_block_swap h,Matrix.mul_assoc,F_sq,Matrix.mul_one]
  rw [Q,P,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,he]
  module

end Bell

#print axioms Bell.mixed_ne
#print axioms Bell.mixed_zero
#print axioms Bell.mixed_walk_square
#print axioms Bell.mixed_block_square
#print axioms Bell.mixed_skew
#print axioms Bell.mixed_block_swap
#print axioms Bell.mixed_exchange
