import Adaptive

/-!
# Amplifications by arbitrary finite ancillas

The proof uses the Kraus representation obtained from the finite
protocol. The amplification applies the same channel to every
matrix block of the ancillary system.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α γ : Type} {d : α → ℕ}

def block (A : Operator (γ × Word d)) (i j : γ) : Op d :=
  A.submatrix (Prod.mk i) (Prod.mk j)

def amplify (φ : Channel d) (A : Operator (γ × Word d)) : Operator (γ × Word d) :=
  Matrix.of fun u v => φ (block A u.1 v.1) u.2 v.2

def CompletelyPositive (φ : Channel d) : Prop :=
  ∀ (γ : Type) (_ : Fintype γ) (A : Operator (γ × Word d)), A.PosSemidef →
    (amplify φ A).PosSemidef

variable [Fintype α] [DecidableEq α]

theorem amplify_sandwich [Fintype γ] [DecidableEq γ] (K : Op d) (A : Operator (γ × Word d)) :
    amplify (sandwich K) A = kronecker (1 : Operator γ) K * A *
      (kronecker (1 : Operator γ) K)ᴴ := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [amplify, Matrix.of_apply, sandwich_apply, block, Matrix.mul_apply,
    submatrix_apply, conjTranspose_apply, Fintype.sum_prod_type, kronecker, kronecker_apply,
    Matrix.one_apply]
  rw [Fintype.sum_eq_single j (fun t ht => by simp [Ne.symm ht])]
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single i (fun t ht => by simp [Ne.symm ht])]
  simp

theorem ProductKraus.completely_positive {φ : Channel d} (h : ProductKraus φ) :
    CompletelyPositive φ := by
  classical
  intro γ inst A ha
  obtain ⟨β, hs, F, he⟩ := h
  have hs' : amplify φ A = ∑ j, amplify (sandwich (tensor (F j))) A := by
    ext u v
    simp only [amplify, Matrix.of_apply, he, Matrix.sum_apply]
  rw [hs']
  refine posSemidef_sum _ fun j _ => ?_
  rw [amplify_sandwich]
  exact ha.mul_mul_conjTranspose_same _

theorem FiniteLOCC.completely_positive {φ : Channel d} (h : FiniteLOCC d φ) :
    CompletelyPositive φ := h.product.completely_positive

end
end PartitionClasses.Labels
