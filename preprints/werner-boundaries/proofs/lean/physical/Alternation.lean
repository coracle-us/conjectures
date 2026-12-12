import TensorOutput

/-! # Alternation and the pure-output model for every singleton product -/
noncomputable section
open Finset Equiv WBDispersion.Permutations
namespace WBBoundary.Physical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
  {q i j k : α} {U : Finset α} {z x : Ket α β} {v : α → Local β}

omit [Fintype α] [Fintype β] [Nonempty β] in
theorem identical_columns (hi : i ∈ U) (hk : k ∈ U) (hik : i ≠ k)
    (hz : Ignores U z) (hv : v i = v k) :
    act (swap i k) (assemble U z v) = assemble U z v := by
  ext w
  have hw (l : α) (hli : l ≠ i) (hlk : l ≠ k) : move (swap i k) w l = w l :=
    congrArg w (swap_apply_of_ne_of_ne hli hlk)
  have he : z (move (swap i k) w) = z w := hz _ _ (fun l hl =>
    hw l (ne_of_mem_of_not_mem hi hl).symm (ne_of_mem_of_not_mem hk hl).symm)
  have hk' : k ∈ U.erase i := mem_erase.mpr ⟨hik.symm,hk⟩
  let f := fun l => v l (move (swap i k) w l)
  let g := fun l => v l (w l)
  have hc : ∏ l ∈ (U.erase i).erase k, f l = ∏ l ∈ (U.erase i).erase k, g l := by
    apply prod_congr rfl
    intro l hl
    exact congrArg (v l).ofLp (hw l (mem_erase.mp (mem_of_mem_erase hl)).1 (mem_erase.mp hl).1)
  have hfi : f i = g k := by simp [f,g,move,hv]
  have hfk : f k = g i := by simp [f,g,move,hv]
  rw [act_apply,show (swap i k)⁻¹ = swap i k by simp,assemble_apply,assemble_apply,he]
  rw [← mul_prod_erase U f hi,← mul_prod_erase U g hi,
    ← mul_prod_erase (U.erase i) f hk',← mul_prod_erase (U.erase i) g hk',hc,hfi,hfk,
    mul_left_comm (g k)]

omit [Fintype α] [Fintype β] in
theorem add_column (hi : i ∈ U) (hz : Ignores U z) (v : α → Local β) (u : Local β)
    (a : ℂ) : assemble U z (Function.update v i (v i + a • u)) =
      assemble U z v + a • assemble U z (Function.update v i u) := by
  obtain ⟨η,hη⟩ := single_factor hi hz v
  have he (w : Local β) := hη (Function.update v i w)
    (fun l hl => Function.update_of_ne (mem_erase.mp hl).1 w v)
  rw [he,hη v (fun _ _ => rfl),he,Function.update_self,Function.update_self,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

omit [Fintype β] in
theorem shift_column (q : α) (hi : i ∈ U) (hk : k ∈ U)
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hz : Ignores U z) (v : α → Local β) (a : ℂ) :
    output q j (assemble U z (Function.update v i (v i + a • v k))) =
      output q j (assemble U z v) := by
  have hv : Function.update v i (v k) i = Function.update v i (v k) k := by simp [hik.symm]
  have he := output_zero q _ (identical_columns hi hk hik hz hv) hij.symm hkj.symm hik
  rw [add_column hi hz,map_add,map_smul,he,smul_zero,add_zero]

theorem Product.model (q : α) (hp : Product U x) :
    ∃ v : α → Local β, Nonempty
      (Outputs U v (fun j => output q j x) (Real.sqrt (H α)*‖x‖)) := by
  obtain ⟨v,z,hv,hz,rfl⟩ := hp
  refine ⟨v,⟨{
    unit := hv
    nonneg := by positivity
    F := fun j w => output q j (assemble U z w)
    eval := fun _ => rfl
    bound := ?_
    shift := fun _ _ _ hi hk hij hkj hik => shift_column q hi hk hij hkj hik hz
    contraction := fun _ hi => output_contraction q v hz hv hi
  }⟩⟩
  intro j w
  refine (output_norm _ _ _).trans ?_
  rw [norm_assemble hz hv w,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (smallH_le q)) (norm_nonneg _))
    (prod_nonneg (fun _ _ => norm_nonneg _))

end WBBoundary.Physical
