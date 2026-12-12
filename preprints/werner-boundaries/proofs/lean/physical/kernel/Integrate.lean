import DifferenceLaws

/-! # Recovering a potential on individual assignments

For each transposition with a fixed anchor, its difference depends only
on the two images. The three-site identity integrates that difference
to a function of a single image.
-/
noncomputable section
open Equiv Finset WBDispersion WBDispersion.Permutations
namespace WBBoundary.Kernel
variable {α : Type*} [Fintype α] [DecidableEq α] {g : Perm α → ℂ}
  {j b : α} {σ τ : Perm α}

theorem Laws.complement (h : Laws g) (hj : j ≠ b) (σ : Perm α)
    (π : Perm α) (hπj : π j = j) (hπb : π b = b) :
    diff g j b (σ*π) = diff g j b σ := by
  let p : α → Prop := fun k => k ≠ j ∧ k ≠ b
  let _ : DecidablePred p := fun k => inferInstanceAs (Decidable (k ≠ j ∧ k ≠ b))
  have he (k : α) : p (π k) ↔ p k := by
    have hj' : π k ≠ j ↔ k ≠ j := by rw [← hπj,π.injective.ne_iff,hπj]
    have hb' : π k ≠ b ↔ k ≠ b := by rw [← hπb,π.injective.ne_iff,hπb]
    exact and_congr hj' hb'
  have hmove : ∀ k, π k ≠ k → p k := by
    intro k hk
    exact ⟨fun h => hk (by rw [h,hπj]),fun h => hk (by rw [h,hπb])⟩
  rw [← Perm.ofSubtype_subtypePerm he hmove]
  generalize π.subtypePerm he = ρ
  induction ρ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap ρ x y hxy ih =>
    rw [map_mul, Perm.ofSubtype_swap_eq, ← mul_assoc]
    exact (h.disjoint _ _ _ _ ⟨x.property.1,fun e => hxy (Subtype.ext e),x.property.2,
      y.property.1.symm,hj⟩ y.property.2 _).symm.trans ih

theorem Laws.depends (h : Laws g) (hj : j ≠ b) (hj' : σ j = τ j) (hb' : σ b = τ b) :
    diff g j b σ = diff g j b τ := by
  have h1 : (τ⁻¹*σ) j = j := by rw [Perm.mul_apply,hj']; simp
  have h2 : (τ⁻¹*σ) b = b := by rw [Perm.mul_apply,hb']; simp
  simpa using h.complement hj τ (τ⁻¹*σ) h1 h2

def potential (b : α) (g : Perm α → ℂ) (j x : α) : ℂ :=
  if j = b ∨ x = b then 0 else diff g j b (swap j x)

theorem Laws.anchor (h : Laws g) (hj : j ≠ b) (hb : σ b = b) :
    diff g j b σ = potential b g j (σ j) := by
  have hne : σ j ≠ b := (σ.injective.ne hj).trans_eq hb
  rw [potential,if_neg (not_or.mpr ⟨hj,hne⟩)]
  exact h.depends hj (swap_apply_left _ _).symm
    (hb.trans (swap_apply_of_ne_of_ne hj.symm hne.symm).symm)

theorem Laws.flipped (h : Laws g) (hj : j ≠ b) (hs : σ j = b) :
    diff g j b σ = -potential b g j (σ b) := by
  have he := h.anchor hj (σ := σ * swap j b) (by rw [Perm.mul_apply,swap_apply_right,hs])
  rw [Perm.mul_apply,swap_apply_left] at he
  rw [← he,diff,diff,mul_assoc,swap_mul_self,mul_one,neg_sub]

theorem Laws.integrate (h : Laws g) (hj : j ≠ b) (σ : Perm α) :
    diff g j b σ = potential b g j (σ j) - potential b g j (σ b) := by
  by_cases hb : σ b = b
  · rw [h.anchor hj hb,hb,show potential b g j b = 0 by simp [potential],sub_zero]
  by_cases hs : σ j = b
  · rw [h.flipped hj hs,hs,show potential b g j b = 0 by simp [potential],zero_sub]
  let i := σ⁻¹ b
  have hi : σ i = b := σ.apply_symm_apply b
  have hij : i ≠ j := fun e => hs (e ▸ hi)
  have hib : i ≠ b := fun e => hb (e ▸ hi)
  have ht : Twins i j b b := ⟨hij,hib,hib,hj,hj⟩
  rw [h.triple i j b ht σ,h.anchor hj (σ := σ * swap i b)
    (by rw [Perm.mul_apply,swap_apply_right,hi]),h.flipped hj (σ := σ * swap i j)
    (by rw [Perm.mul_apply,swap_apply_right,hi]),Perm.mul_apply,Perm.mul_apply,
    swap_apply_of_ne_of_ne hij.symm hj,swap_apply_of_ne_of_ne hib.symm hj.symm,sub_eq_add_neg]

end WBBoundary.Kernel
