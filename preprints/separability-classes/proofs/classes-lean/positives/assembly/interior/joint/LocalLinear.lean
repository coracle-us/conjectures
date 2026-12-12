import TensorOps

/-!
# Arbitrary local matrices preserve block products

Acting at a single site changes just the factor of its block. No
assumption about invertibility or about a nonzero output is needed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset Function

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ}

def atSite (d : α → ℕ) (i : α) (M : Operator (Fin (d i))) : Factors d :=
  update (fun k => (1 : Operator (Fin (d k)))) i M

theorem atSite_on (i : α) (M : Operator (Fin (d i))) (u : Word d) (a : Fin (d i)) :
    tensor (atSite d i M) u (update u i a) = M (u i) a := by
  rw [tensor_apply, Fintype.prod_eq_single i]
  · simp [atSite]
  · intro j hj
    simp [atSite, update_of_ne hj]

theorem atSite_off (i : α) (M : Operator (Fin (d i))) (u v : Word d)
    (h : v ∉ Set.range (update u i)) : tensor (atSite d i M) u v = 0 := by
  obtain ⟨j, hj, hv⟩ : ∃ j, j ≠ i ∧ u j ≠ v j := by
    by_contra! hs
    apply h
    refine ⟨v i, funext fun j => ?_⟩
    by_cases he : j = i
    · subst j
      exact update_self _ _ _
    · rw [update_of_ne he, hs j he]
  rw [tensor_apply]
  exact prod_eq_zero (mem_univ j) (by simp [atSite, update_of_ne hj, hv])

theorem atSite_action (i : α) (M : Operator (Fin (d i))) (x : Word d → ℂ) (u : Word d) :
    (tensor (atSite d i M) *ᵥ x) u = ∑ a, M (u i) a * x (update u i a) := by
  rw [mulVec_apply, dotProduct]
  symm
  apply Fintype.sum_of_injective (update u i) (update_injective _ _)
  · intro v hv
    change tensor (atSite d i M) u v * x v = 0
    rw [atSite_off i M u v hv, zero_mul]
  · intro a
    rw [← atSite_on i M u a]
    rfl

theorem atSite_product {P : Setoid α} {x : Word d → ℂ} (hx : BlockProduct P x)
    (i : α) (M : Operator (Fin (d i))) :
    BlockProduct P (tensor (atSite d i M) *ᵥ x) := by
  classical
  obtain ⟨a, ha, he⟩ := hx
  let b := Quotient.mk P i
  let f : Word d → ℂ := fun u => ∑ r, M (u i) r * a b (update u i r)
  let g : Quotient P → Word d → ℂ := update a b f
  have hg (c : Quotient P) (hc : c ≠ b) : g c = a c := update_of_ne hc f a
  have hg0 : g b = f := update_self _ _ _
  refine ⟨g, ?_, ?_⟩
  · intro c u v huv
    by_cases hc : c = b
    · subst c
      rw [hg0]
      apply sum_congr rfl
      intro r _
      rw [huv i rfl]
      apply congrArg
      apply ha
      intro j hj
      by_cases hji : j = i
      · subst j
        simp
      · rw [update_of_ne hji, update_of_ne hji, huv j hj]
    · rw [hg c hc, ha c u v huv]
  · intro u
    rw [atSite_action, ← mul_prod_erase _ _ (mem_univ b), hg0]
    unfold f
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro r _
    rw [he, ← mul_prod_erase _ (fun c => a c (update u i r)) (mem_univ b), mul_assoc]
    congr 2
    apply prod_congr rfl
    intro c hc
    have hn := (mem_erase.mp hc).1
    rw [hg c hn]
    apply ha
    intro j hj
    exact update_of_ne (fun h => hn (hj.symm.trans (congrArg (Quotient.mk P) h))) r u

end
end PartitionClasses.Labels
