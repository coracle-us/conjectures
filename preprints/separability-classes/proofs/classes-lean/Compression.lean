import TraceBound
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Compression to the support

Lift coordinates on the range of ρ by a linear section. If P is
Hermitian and kills the kernel of ρ, then the compressed matrix of P
determines P by congruence. No spectral decomposition is needed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PartitionClasses
noncomputable section
open Matrix Module

variable {ι α : Type} [Fintype ι] {ρ : Operator ι}

theorem split_range (ρ : Operator ι) :
    ∃ A : Matrix ι (Fin ρ.rank) ℂ, ∃ B : Matrix (Fin ρ.rank) ι ℂ,
      ∀ x, ρ *ᵥ ((A * B) *ᵥ x) = ρ *ᵥ x := by
  classical
  let f := ρ.mulVecLin
  let e : f.range ≃ₗ[ℂ] Fin ρ.rank → ℂ := (finBasis ℂ f.range).equivFun
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrix' (g.comp e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap.comp f.rangeRestrict), ?_⟩
  intro x
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

theorem reconstruct {A : Matrix ι (Fin ρ.rank) ℂ} {B : Matrix (Fin ρ.rank) ι ℂ}
    (hs : ∀ x, ρ *ᵥ ((A * B) *ᵥ x) = ρ *ᵥ x)
    {P : Operator ι} (hp : P.IsHermitian)
    (hk : ∀ x, ρ *ᵥ x = 0 → P *ᵥ x = 0) :
    Bᴴ * (Aᴴ * P * A) * B = P := by
  have ht : P * (A * B) = P := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    apply sub_eq_zero.mp
    rw [← mulVec_sub]
    exact hk _ (by rw [mulVec_sub,hs,sub_self])
  have hu := congrArg conjTranspose ht
  rw [conjTranspose_mul,conjTranspose_mul,hp.eq] at hu
  rw [← Matrix.mul_assoc Bᴴ (Aᴴ * P) A, ← Matrix.mul_assoc Bᴴ Aᴴ P,hu, Matrix.mul_assoc,ht]

def inflate {r : ℕ} (B : Matrix (Fin r) ι ℂ) :
    Operator (Fin r) →ₗ[ℂ] Operator ι where
  toFun X := Bᴴ * X * B
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem support_card_bound [Fintype α] {p : α → Operator ι}
    (hp : ∀ i, Normalized (p i)) (ha : AffineIndependent ℝ p)
    (hk : ∀ i x, ρ *ᵥ x = 0 → p i *ᵥ x = 0) :
    Fintype.card α ≤ ρ.rank ^ 2 := by
  obtain ⟨A,B,hs⟩ := split_range ρ
  let q := fun i => Aᴴ * p i * A
  have he : inflate B ∘ q = p := funext fun i => reconstruct hs (hp i).1 (hk i)
  have hl : LinearIndependent ℂ q := by
    apply LinearIndependent.of_comp (inflate B)
    rw [he]
    exact complex_independent (real_independent ha (fun i => (hp i).2)) (fun i => (hp i).1)
  simpa only [Operator, finrank_matrix, finrank_self, mul_one, Fintype.card_fin, pow_two]
    using hl.fintype_card_le_finrank

end
end PartitionClasses
