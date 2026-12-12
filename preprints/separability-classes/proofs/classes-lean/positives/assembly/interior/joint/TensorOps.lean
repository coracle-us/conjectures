import WBInterior

/-!
# Product matrices and local instruments

All matrices are indexed by ordinary computational words. The entries
of a product operator multiply the corresponding local entries. Thus
local completeness identities imply the global Kraus identity.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Finset Matrix

variable {α : Type} {d : α → ℕ}

abbrev Factors (d : α → ℕ) := ∀ i, Operator (Fin (d i))

abbrev Channel (d : α → ℕ) := Op d →ₗ[ℂ] Op d

variable [Fintype α]

def tensor (F : Factors d) : Op d :=
  Matrix.of fun u v => ∏ i, F i (u i) (v i)

theorem tensor_apply (F : Factors d) (u v : Word d) :
    tensor F u v = ∏ i, F i (u i) (v i) := rfl

theorem tensor_one (d : α → ℕ) : tensor (d := d) (fun _ => 1) = 1 := by
  ext u v
  simp only [tensor_apply, Matrix.one_apply, Fintype.prod_ite_zero, prod_const_one]
  simp only [← funext_iff]

theorem tensor_star (F : Factors d) : (tensor F)ᴴ = tensor (d := d) (fun i => (F i)ᴴ) := by
  ext u v
  simp only [conjTranspose_apply, tensor_apply, Complex.star_def, map_prod]

variable [DecidableEq α]

theorem tensor_mul (F G : Factors d) :
    tensor F * tensor G = tensor (d := d) (fun i => F i * G i) := by
  ext u v
  simp only [Matrix.mul_apply, tensor_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => F i (u i) k * G i k (v i))).symm

variable {κ : α → Type} [∀ i, Fintype (κ i)]

abbrev Instrument (d : α → ℕ) (κ : α → Type) := ∀ i, κ i → Operator (Fin (d i))

def Complete (F : Instrument d κ) := ∀ i, ∑ a, (F i a)ᴴ * F i a = 1

def branch (F : Instrument d κ) (a : ∀ i, κ i) : Op d :=
  tensor (d := d) (fun i => F i (a i))

theorem tensor_sum (F : Instrument d κ) :
    ∑ a, branch F a = tensor (d := d) (fun i => ∑ j, F i j) := by
  ext u v
  simp only [Matrix.sum_apply, branch, tensor_apply]
  exact (Fintype.prod_sum (fun i a => F i a (u i) (v i))).symm

theorem complete_tensor {F : Instrument d κ} (h : Complete F) :
    ∑ a, (branch F a)ᴴ * branch F a = 1 := by
  have he := tensor_sum (d := d) (fun i a => (F i a)ᴴ * F i a)
  simp only [branch, tensor_star, tensor_mul]
  unfold Complete at h
  simpa only [branch, h, tensor_one] using he

def sandwich (K : Op d) : Channel d where
  toFun A := K * A * Kᴴ
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

theorem sandwich_apply (K A : Op d) : sandwich K A = K * A * Kᴴ := rfl

theorem sandwich_pure (K : Op d) (x : Word d → ℂ) :
    sandwich K (projector x) = projector (K *ᵥ x) := by
  rw [sandwich_apply, projector, projector, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem complete_trace {F : Instrument d κ} (h : Complete F) (A : Op d) :
    ∑ a, (sandwich (branch F a) A).trace = A.trace := by
  simp only [sandwich_apply, Matrix.trace_mul_cycle _ A]
  rw [← trace_sum, ← Matrix.sum_mul, complete_tensor h, one_mul]

end
end PartitionClasses.Labels
