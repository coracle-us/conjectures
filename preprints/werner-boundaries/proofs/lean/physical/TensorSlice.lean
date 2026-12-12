import SignedGram

/-! # A local tensor factor and its norm-one contraction -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace WBBoundary.Physical

abbrev Rest {α : Type*} (q : α) (β : Type*) := Ket (Others q) β

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

def tensor (q : α) : Local β →ₗ[ℂ] Rest q β →ₗ[ℂ] Ket α β where
  toFun x :=
    { toFun := fun η => WithLp.toLp 2 (fun w => x (w q) * η (fun i => w i.val))
      map_add' := by
        intro η θ
        ext w
        change x (w q) * (η _ + θ _) = x (w q) * η _ + x (w q) * θ _
        rw [mul_add]
      map_smul' := by
        intro a η
        ext w
        change x (w q) * (a * η _) = a * (x (w q) * η _)
        rw [mul_left_comm] }
  map_add' := by
    intro x y
    ext η w
    change (x (w q) + y (w q)) * η _ = x (w q) * η _ + y (w q) * η _
    rw [add_mul]
  map_smul' := by
    intro a x
    ext η w
    change a * x (w q) * η _ = a * (x (w q) * η _)
    rw [mul_assoc]

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem tensor_apply (q : α) (x : Local β) (η : Rest q β) (w : Word α β) :
    tensor q x η w = x (w q) * η (fun i => w i.val) := rfl

theorem tensor_inner (q : α) (x y : Local β) (η θ : Rest q β) :
    inner ℂ (tensor q x η) (tensor q y θ) = inner ℂ x y * inner ℂ η θ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  let e := Equiv.piSplitAt q (fun _ => β)
  let f : β × (Others q → β) → ℂ := fun u => inner ℂ (x u.1) (y u.1) *
    inner ℂ (η u.2) (θ u.2)
  calc
    _ = ∑ w, f (e w) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [tensor_apply, e, f, Equiv.piSplitAt_apply,RCLike.inner_apply,map_mul]
      ring
    _ = ∑ u, f u := e.sum_comp f
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_mul]; simp only [f, Finset.mul_sum]

theorem tensor_norm (q : α) (x : Local β) (η : Rest q β) :
    ‖tensor q x η‖ = ‖x‖ * ‖η‖ := by
  have he := tensor_inner q x x η η
  simp only [inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact Complex.ofReal_injective (by push_cast; exact he)

def extract (q : α) (η : Rest q β) : Ket α β →ₗ[ℂ] Local β :=
  LinearMap.adjoint ((tensor q).flip η)

theorem extract_tensor (q : α) (x : Local β) (η θ : Rest q β) :
    extract q η (tensor q x θ) = inner ℂ η θ • x := by
  apply ext_inner_left ℂ
  intro y
  rw [extract,LinearMap.adjoint_inner_right,LinearMap.flip_apply,tensor_inner,
    inner_smul_right,mul_comm]

theorem extract_norm (q : α) (η : Rest q β) (w : Ket α β) :
    ‖extract q η w‖ ≤ ‖η‖ * ‖w‖ := by
  let v := extract q η w
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  calc
    ‖v‖ * ‖extract q η w‖ = ‖inner ℂ v v‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
    _ = ‖inner ℂ (tensor q v η) w‖ := congrArg norm
      (LinearMap.adjoint_inner_right ((tensor q).flip η) v w)
    _ ≤ ‖tensor q v η‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = _ := by rw [tensor_norm,mul_assoc]

theorem tensor_contraction (q : α) (x : Local β) (hx : ‖x‖ = 1) (η : Rest q β) :
    ∃ f : Ket α β →ₗ[ℂ] Local β, (∀ w, ‖f w‖ ≤ ‖w‖) ∧
      f (tensor q x η) = (‖tensor q x η‖:ℂ) • x ∧
      ∀ (y : Local β) (θ : Rest q β), ∃ a : ℂ, f (tensor q y θ) = a • y := by
  refine ⟨(‖η‖:ℂ)⁻¹ • extract q η,?_,?_,?_⟩
  · intro w
    rw [LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (extract_norm _ _ _) (by positivity)).trans ?_
    by_cases he : ‖η‖ = 0
    · rw [he,_root_.inv_zero,zero_mul]
      exact norm_nonneg _
    rw [inv_mul_cancel_left₀ he]
  · rw [LinearMap.smul_apply,extract_tensor,smul_smul,tensor_norm,hx,one_mul]
    congr 1
    change (‖η‖:ℂ)⁻¹ * inner ℂ η η = _
    have e : inner ℂ η η = (‖η‖:ℂ)^2 := inner_self_eq_norm_sq_to_K η
    by_cases h : (‖η‖:ℂ) = 0
    · simp [h]
    rw [e,sq,inv_mul_cancel_left₀ h]
  intro y θ
  rw [LinearMap.smul_apply,extract_tensor,smul_smul]
  exact ⟨_,rfl⟩

end WBBoundary.Physical
