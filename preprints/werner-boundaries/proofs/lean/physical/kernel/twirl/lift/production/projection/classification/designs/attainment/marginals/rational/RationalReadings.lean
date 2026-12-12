import WBMarginals

/-! # Rationality of invariant tensors from their permutation readings

A rational-linear projection of the scalar field onto the rationals
preserves the complex span of the zero-one permutation matrices.
Consequently rational permutation readings determine rational entries,
including when the permutation matrices are linearly dependent.
-/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


def Q (z : ℂ) : Prop := ∃ q : ℚ, z = q

def Entries {α β : Type} (X : Matrix α β ℂ) : Prop := ∀ i j, Q (X i j)

theorem split_scalar : ∃ f : ℂ →ₗ[ℚ] ℂ, (∀ z, Q (f z)) ∧ ∀ z, Q z → f z = z := by
  let L := Algebra.linearMap ℚ ℂ
  have hL : Function.Injective L := by
    intro a b h
    exact Rat.cast_injective (α:=ℂ) h
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨L.comp g,fun z => ⟨g z,rfl⟩,?_⟩
  rintro _ ⟨q,rfl⟩
  change L ((g.comp L) q) = L q
  rw [hg,LinearMap.id_apply]

def project (f : ℂ →ₗ[ℚ] ℂ) (X : Operator ι β) : Operator ι β :=
  Matrix.of fun i j => f (X i j)

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem project_apply (f : ℂ →ₗ[ℚ] ℂ) (X : Operator ι β) (i j) :
    project f X i j = f (X i j) := rfl

omit [Nonempty β] in
theorem project_werner (f : ℂ →ₗ[ℚ] ℂ) (hx : Werner X) : Werner (project f X) := by
  have h (T : Operator ι β) (hT : T ∈ permSpace ι β) :
      ∀ a : ℂ, Werner (project f (a • T)) := by
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨σ,rfl⟩ := hT
      intro a
      have he : project f (a • permOp (α:=β) σ) = f a • P β σ⁻¹ := by
        ext u v
        simp [project,permOp,P,mul_ite,apply_ite f]
      rw [he]
      exact (werner_of_commute (fun U => collective_commute U _)).smul _
    | zero =>
      intro a
      have he : project f (a • (0 : Operator ι β)) = 0 := by ext; simp [project]
      rw [he]
      exact werner_of_commute (fun _ => Commute.zero_right _)
    | add T U _ _ hT hU =>
      intro a
      have he : project f (a • (T+U)) = project f (a • T) + project f (a • U) := by
        ext i j
        rw [smul_add,project_apply,Matrix.add_apply,map_add]
        rfl
      rw [he]
      exact werner_add (hT _) (hU _)
    | smul a T _ hT =>
      intro b
      rw [smul_smul]
      exact hT _
  simpa using h X (schur_weyl hx) 1

omit [Nonempty β] in
theorem project_read (f : ℂ →ₗ[ℚ] ℂ) (X : Operator ι β) (σ : Perm ι) :
    readings (project f X) σ = f (readings X σ) := by
  rw [read_entries,read_entries,map_sum]
  rfl

omit [Nonempty β] in
theorem rational_invariant (hx : Werner X) (hq : ∀ σ, Q (readings X σ)) : Entries X := by
  obtain ⟨f,hf,he⟩ := split_scalar
  have h : project f X = X := by
    apply invariant_eq (project_werner f hx) hx
    exact funext (fun σ => (project_read f X σ).trans (he _ (hq σ)))
  rw [← h]
  exact fun _ _ => hf _

end WBBoundary.Rational
