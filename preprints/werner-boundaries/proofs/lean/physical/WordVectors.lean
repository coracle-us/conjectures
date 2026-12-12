import PermWerner
import WBBoundary

/-! # Permutations acting on complex tensors in the word basis -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace WBBoundary.Physical

abbrev Local (β : Type*) := EuclideanSpace ℂ β
abbrev Ket (α β : Type*) := Local (Word α β)

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def proj (x : Ket α β) : Operator α β :=
  Matrix.of fun u v => x u * conj (x v)

omit [DecidableEq β] in
theorem proj_trace (x : Ket α β) : (proj x).trace = (‖x‖:ℂ)^2 := by
  refine Eq.trans (b := inner ℂ x x) ?_ (inner_self_eq_norm_sq_to_K x)
  simp only [Matrix.trace,diag_apply,proj,Matrix.of_apply,PiLp.inner_apply,RCLike.inner_apply]

omit [DecidableEq α] [DecidableEq β] in
theorem proj_psd (x : Ket α β) : (proj x).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star x.ofLp

def reword (σ : Perm α) : Perm (Word α β) where
  toFun w := move σ w
  invFun w := move σ⁻¹ w
  left_inv := by intro w; funext i; simp [move]
  right_inv := by intro w; funext i; simp [move]

def act (σ : Perm α) : Ket α β →ₗ[ℂ] Ket α β where
  toFun x := WithLp.toLp 2 (fun w => x (move σ⁻¹ w))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem act_apply (σ : Perm α) (x : Ket α β) (w : Word α β) :
    act σ x w = x (move σ⁻¹ w) := rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem act_comp (σ τ : Perm α) (x : Ket α β) : act τ (act σ x) = act (σ*τ) x := by
  rw [show σ*τ = ((τ⁻¹)*(σ⁻¹))⁻¹ by simp]
  ext w
  simp only [act_apply,inv_inv]
  rfl

omit [DecidableEq β] in
theorem act_norm (σ : Perm α) (x : Ket α β) : ‖act σ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (reword σ⁻¹) (fun w => ‖x w‖^2)

omit [DecidableEq β] in
theorem act_inner (σ : Perm α) (x y : Ket α β) :
    inner ℂ (act σ x) y = inner ℂ x (act σ⁻¹ y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Fintype.sum_equiv (reword σ⁻¹)
  intro u
  simp only [act_apply, reword, Equiv.coe_fn_mk,inv_inv]
  have he : move σ (move σ⁻¹ u) = u := (reword σ).right_inv u
  rw [he]

theorem inner_read (σ : Perm α) (x : Ket α β) :
    inner ℂ x (act σ x) = readings (proj x) σ := by
  simp only [readings,Matrix.trace,diag_apply,Matrix.mul_apply,P,proj,Matrix.of_apply,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',mem_univ,if_true,PiLp.inner_apply,
    RCLike.inner_apply,act_apply]
  apply Fintype.sum_equiv (reword σ⁻¹)
  intro u
  simp only [reword,Equiv.coe_fn_mk]
  have he : move σ (move σ⁻¹ u) = u := (reword σ).right_inv u
  rw [he]

theorem act_gram (σ τ : Perm α) (x : Ket α β) :
    inner ℂ (act σ x) (act τ x) = readings (proj x) (τ*σ⁻¹) := by
  rw [act_inner,act_comp,inner_read]

def Y (X : Operator α β) : Mat α := Matrix.of fun i j =>
  restricted i j (fun σ => sgn σ * readings X σ)

theorem Y_rows (X : Operator α β) (i : α) :
    ∑ j, Y X i j = ∑ σ, sgn σ * readings X σ := restricted_total i _

theorem Y_add (X Z : Operator α β) : Y (X+Z) = Y X + Y Z := by
  ext i j
  simp only [Y,Matrix.of_apply,restricted,readings,add_mul,trace_add,mul_add,
    Matrix.add_apply,← Finset.sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

theorem Y_smul (X : Operator α β) (a : ℂ) : Y (a • X) = a • Y X := by
  ext i j
  simp only [Y,Matrix.of_apply,restricted,readings,Matrix.smul_mul,trace_smul,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_ite,mul_zero,mul_left_comm a]

end WBBoundary.Physical
