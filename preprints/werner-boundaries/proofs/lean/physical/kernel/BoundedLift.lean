import AntiRange

/-! # A single bounded Hermitian choice of representative -/
noncomputable section
open Equiv Matrix WBDispersion WBDispersion.Permutations WBBoundary.Physical
open scoped ComplexConjugate Matrix.Norms.Elementwise
namespace WBBoundary.Kernel

theorem section_exists {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] (f : M →ₗ[ℂ] N) :
    ∃ g : N →ₗ[ℂ] M, ∀ x ∈ LinearMap.range f, f (g x) = x := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun y => by
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x,Subtype.ext hx⟩))
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  refine ⟨u.comp v,fun x hx => ?_⟩
  let y : f.range := ⟨x,hx⟩
  have he : v x = y := LinearMap.congr_fun hv y
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (LinearMap.congr_fun hu y)

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

def sym (α β : Type*) : Operator α β →ₗ[ℝ] Operator α β where
  toFun A := (1/2:ℂ) • (A+Aᴴ)
  map_add' A B := by
    rw [Matrix.conjTranspose_add,add_add_add_comm,smul_add]
  map_smul' a A := by
    simp only [Matrix.conjTranspose_smul,star_trivial,← smul_add,RingHom.id_apply]
    rw [smul_comm]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem sym_hermitian (A : Operator α β) : (sym α β A).IsHermitian := by
  change ((1/2:ℂ) • (A+Aᴴ))ᴴ = _
  simp [sym,Matrix.conjTranspose_smul,add_comm]

theorem sym_preserves {X : Operator α γ} (hx : X.IsHermitian)
    {A : Operator α β} (he : readings A = readings X) : readings (sym α β A) = readings X := by
  funext σ
  change moments α β ((1/2:ℂ) • (A+Aᴴ)) σ = _
  rw [map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change (1/2:ℂ) * (readings A σ + readings Aᴴ σ) = readings X σ
  rw [star_read,he,← star_read,hx.eq]
  ring

theorem linear_lift (α β γ : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] :
    ∃ L : Operator α γ →L[ℝ] Operator α β,
      (∀ X, (L X).IsHermitian) ∧
      ∀ X : Operator α γ, X.IsHermitian → (∃ A : Operator α β, readings A = readings X) →
        readings (L X) = readings X := by
  obtain ⟨u,hu⟩ := section_exists (moments α β)
  let L := (sym α β).comp ((u.comp (moments α γ)).restrictScalars ℝ)
  refine ⟨LinearMap.toContinuousLinearMap L, fun X => sym_hermitian _, ?_⟩
  intro X hx h
  exact sym_preserves hx (hu _ h)

theorem bounded_lift (hd : Fintype.card α - 2 ≤ Fintype.card β) (b : α)
    (γ : Type*) [Fintype γ] [DecidableEq γ] :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Operator α γ, X.IsHermitian → Y X = 0 →
      ∃ A : Operator α β, A.IsHermitian ∧ readings A = readings X ∧ ‖A‖ ≤ c * ‖X‖ := by
  obtain ⟨L,hL,hR⟩ := linear_lift α β γ
  obtain ⟨M,hM,hbound⟩ := L.isBoundedLinearMap.bound
  exact ⟨M,hM,fun X hx hz => ⟨L X,hL X,hR X hx (lift hd b hz),hbound X⟩⟩

end WBBoundary.Kernel
