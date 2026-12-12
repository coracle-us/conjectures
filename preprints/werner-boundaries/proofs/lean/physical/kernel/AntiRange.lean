import LowZero

/-! # The corresponding one-missing-level result for proper marginals -/
noncomputable section
open Equiv Finset Matrix WBDispersion WBDispersion.Permutations WBBoundary.Physical
namespace WBBoundary.Kernel
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {i j : α} {f : Perm α → ℂ}

omit [DecidableEq β] in
theorem one_pair (hd : Fintype.card α - 1 ≤ Fintype.card β) (h : i ≠ j) :
    ∃ w : Word α β, ∀ τ : Perm α, move τ w = w ↔ τ = 1 ∨ τ = swap i j := by
  let a := fun k => if k = i then j else k
  have ha (k : α) : a k ∈ (univ.erase i) := by
    by_cases he : k = i
    · simp [a,he,h.symm]
    simp [a,he]
  have hn : Fintype.card ↥(univ.erase i) ≤ Fintype.card β := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  let w : Word α β := fun k => e ⟨_,ha k⟩
  have hw (k l : α) : w k = w l ↔ a k = a l := e.injective.eq_iff.trans Subtype.ext_iff
  have hf : w = move (swap i j) w := swap_fixes ((hw _ _).mpr (by simp [a]))
  have ht (σ : Perm α) (he : move σ w = w) (hi : σ i = i) : σ = 1 := by
    apply Perm.ext
    intro k
    by_cases hk : k = i
    · exact hk ▸ hi
    have hki : σ k ≠ i := fun g => hk (σ.injective (g.trans hi.symm))
    simpa [a,hki,hk] using (hw (σ k) k).mp (congrFun he k)
  refine ⟨w,fun τ => ⟨fun he => ?_,?_⟩⟩
  · by_cases hi : τ i = i
    · exact Or.inl (ht _ he hi)
    have he' : τ i = j := by simpa [a,hi] using (hw (τ i) i).mp (congrFun he i)
    have h1 := ht (swap i j * τ) (by rw [move_mul,← hf,he])
      (by rw [Perm.mul_apply,he',swap_apply_right])
    right
    rw [← inv_eq_iff_mul_eq_one.mpr h1]; simp
  rintro (rfl|rfl)
  · rfl
  exact hf.symm

theorem Kills.single (h : Kills β f) (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (hi : i ≠ j) (σ : Perm α) : f σ + f (σ*swap i j) = 0 := by
  obtain ⟨w,hw⟩ := one_pair hd hi
  have he : 1 ≠ swap i j := by
    intro e
    exact hi ((congrArg (fun τ : Perm α => τ i) e).trans (swap_apply_left i j))
  have hf (τ : Perm α) : move (σ*τ) (move σ⁻¹ w) = w ↔ τ = 1 ∨ τ = swap i j := by
    rw [← move_mul,inv_mul_cancel_left,hw]
  calc
    _ = ∑ τ ∈ ({1,swap i j} : Finset (Perm α)), f (σ*τ) := by rw [sum_pair he,mul_one]
    _ = ∑ τ, if move τ (move σ⁻¹ w) = w then f τ else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun τ _ => σ*τ) (fun τ _ => σ⁻¹*τ) ?_ ?_ ?_ ?_ ?_
      · intro τ hτ
        exact mem_filter.mpr ⟨mem_univ _,(hf τ).mpr (by simpa using hτ)⟩
      · intro τ hτ
        have hl := (mem_filter.mp hτ).2
        simpa using (hf (σ⁻¹*τ)).mp (by simpa using hl)
      · intro τ _; simp
      · intro τ _; simp
      · intro τ _; rfl
    _ = 0 := h _ _

theorem Kills.alternating (h : Kills β f) (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (σ : Perm α) : f σ = sgn σ * f 1 := by
  induction σ using Perm.swap_induction_on' with
  | one => rw [sgn_one,one_mul]
  | mul_swap σ i j hij ih =>
    rw [sgn_mul,sgn_swap hij]
    linear_combination h.single hd hij σ - ih

theorem anti_lift (hd : Fintype.card α - 1 ≤ Fintype.card β)
    {X : Operator α γ} (hx : anti X = 0) :
    ∃ A : Operator α β, readings A = readings X := by
  change readings X ∈ LinearMap.range (moments α β)
  by_contra hn
  obtain ⟨φ,hφ,hr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hkill : Kills β (weight φ) := by
    intro w u
    have he : φ (moments α β (Matrix.single w u 1)) ∈
        Submodule.map φ (LinearMap.range (moments α β)) :=
      Submodule.mem_map.mpr ⟨_,LinearMap.mem_range_self _ _,rfl⟩
    rw [hr,Submodule.mem_bot,eval_dual] at he
    simpa only [moments_unit,ite_mul,one_mul,zero_mul] using he
  apply hφ
  rw [eval_dual]
  calc
    _ = (∑ σ, sgn σ * readings X σ) * weight φ 1 := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro σ _
      rw [hkill.alternating hd σ,mul_comm (sgn σ) (readings X σ),mul_assoc]
    _ = 0 := by rw [show ∑ σ, sgn σ * readings X σ = 0 from hx,zero_mul]

end WBBoundary.Kernel
