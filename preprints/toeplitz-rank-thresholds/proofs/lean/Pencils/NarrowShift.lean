import Pencils.Rank

/-! The first chain alone gives a one-direction bound, including exponent a. -/
noncomputable section
namespace Pencils
open Module

variable {K H J : Type*} [Field K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] {a b : ℕ} {g : ℕ → ℕ → J → H} {A : Module.End K H}

theorem single_rank_bound (hA : Horizontal a b A g)
    (hx : finrank K (rect K g a b) + 2 ≤ finrank K (rect K g (a+1) b)) :
    2*(a+1) ≤ finrank K H := by
  have hv := hx.trans (Submodule.finrank_mono east_le)
  obtain ⟨F,G,hF,hG,⟨_,⟨q,h,hq,rfl⟩,_,⟨r,k,hr,rfl⟩,hd⟩,_⟩ := project_lists hv hv
  suffices ∀ i, i < a+1 → ∃ x ∈ vanish ⊤ (first A F) (first A G) i,
      ∃ y ∈ vanish ⊤ (first A F) (first A G) i, minor (first A F i) (first A G i) x y ≠ 0 from
    le_trans (Nat.le_add_left _ _) ((triangular this).trans (Submodule.finrank_le ⊤))
  intro i hi
  have hp : (a-i)+i = a := by omega
  refine ⟨_,lower_first hA hF hG hp.le hq h,_,lower_first hA hF hG hp.le hr k,?_⟩
  simp only [minor,first,LinearMap.comp_apply,hA.iterate hp.le hq.le,hA.iterate hp.le hr.le,hp]
  exact hd

end Pencils
