import SingletonProducts

/-! # The distinguished column at a singleton site -/
noncomputable section
open Finset Equiv WBDispersion.Permutations
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
  {q i : α} {σ : Perm α} {U : Finset α} {z : Ket α β}

omit [Fintype β] [Nonempty β] in
theorem act_tensor (hσ : σ ∈ fiber q i) (v : Local β) (η : Rest i β) :
    ∃ θ : Rest q β, act σ (tensor i v η) = tensor q v θ := by
  have hq : σ⁻¹ i = q := by rw [← mem_fiber.mp hσ]; simp
  let g : Others i → Others q := fun k => ⟨σ⁻¹ k.val, by
    rw [← hq]
    exact σ.symm.injective.ne k.property⟩
  refine ⟨WithLp.toLp 2 (fun w => η (w ∘ g)), ?_⟩
  ext w
  rw [act_apply,tensor_apply,tensor_apply,show move σ⁻¹ w i = w q from congrArg w hq]
  rfl

omit [Fintype β] [Nonempty β] in
theorem output_tensor (q i : α) (v : Local β) (η : Rest i β) :
    ∃ θ : Rest q β, output q i (tensor i v η) = tensor q v θ := by
  have hσ (σ : Perm α) : ∃ θ : Rest q β,
      σ ∈ fiber q i → act σ (tensor i v η) = tensor q v θ := by
    by_cases h : σ ∈ fiber q i
    · obtain ⟨θ,hθ⟩ := act_tensor h v η
      exact ⟨θ,fun _ => hθ⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose f hf using hσ
  refine ⟨(Real.sqrt (smallH α):ℂ)⁻¹ • ∑ σ ∈ fiber q i, sgn σ • f σ,?_⟩
  rw [output_apply,average_apply,map_smul,map_sum]
  refine congrArg (_ • ·) (sum_congr rfl ?_)
  intro σ hσ
  rw [map_smul,hf σ hσ]

theorem output_contraction (q : α) (v : α → Local β) (hz : Ignores U z)
    (hv : ∀ i ∈ U, ‖v i‖ = 1) (hi : i ∈ U) :
    ∃ f : Ket α β →ₗ[ℂ] Local β, (∀ w, ‖f w‖ ≤ ‖w‖) ∧
      f (output q i (assemble U z v)) = (‖output q i (assemble U z v)‖ : ℂ) • v i ∧
      ∀ k ∈ U, ∃ a : ℂ, f (output q k (assemble U z v)) = a • v k := by
  have h (k : α) (hk : k ∈ U) :
      ∃ η : Rest q β, output q k (assemble U z v) = tensor q (v k) η := by
    obtain ⟨θ,hθ⟩ := single_factor hk hz v
    rw [hθ v (fun _ _ => rfl)]
    exact output_tensor _ _ _ _
  obtain ⟨η,hη⟩ := h i hi
  obtain ⟨f,hf,hfi,hfk⟩ := tensor_contraction q (v i) (hv i hi) η
  refine ⟨f,hf,by rwa [hη],?_⟩
  intro k hk
  obtain ⟨θ,hθ⟩ := h k hk
  rw [hθ]
  exact hfk _ _

end WBBoundary.Physical
