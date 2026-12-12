import Compression
import Mathlib.Analysis.Matrix.Order

/-!
# The rank-squared bound for positive ensembles

A vector in the kernel of a positive mixture gives a vanishing sum of
nonnegative quadratic forms. Each term with positive weight kills that
vector, so the same support compression works for all of them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {ι α : Type} [Fintype ι] {ρ : Operator ι} {s : Set (Operator ι)}

def Density (ρ : Operator ι) := ρ.PosSemidef ∧ ρ.trace = 1

theorem Density.normalized (h : Density ρ) : Normalized ρ := ⟨h.1.isHermitian,h.2⟩

theorem positive_kernel [Fintype α] {p : α → Operator ι} {w : α → ℝ}
    (hp : ∀ i, (p i).PosSemidef) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i • p i = ρ) :
    ∀ i x, ρ *ᵥ x = 0 → p i *ᵥ x = 0 := by
  intro i x hx
  have h : star x ⬝ᵥ ρ *ᵥ x = 0 := by rw [hx,dotProduct_zero]
  rw [← hs,sum_mulVec,dotProduct_sum] at h
  simp only [smul_mulVec,dotProduct_smul] at h
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun j _ => smul_nonneg (hw j).le ((hp j).dotProduct_mulVec_nonneg x))).mp h i (mem_univ _)
  exact ((hp i).dotProduct_mulVec_zero_iff x).mp
    ((smul_eq_zero.mp hi).resolve_left (hw i).ne')

/-- A positive ensemble of size at most the square of the rank. The
selected matrices all belong to the original generating set. -/
theorem rank_ensemble (hs : ∀ A ∈ s, Density A) (hρ : ρ ∈ convexHull ℝ s) :
    ∃ (α : Type) (_ : Fintype α), Nonempty α ∧ Fintype.card α ≤ ρ.rank^2 ∧
      ∃ (p : α → Operator ι) (w : α → ℝ), (∀ i, p i ∈ s) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • p i = ρ := by
  obtain ⟨α,inst,p,w,hp,ha,hw,h1,hsum⟩ := eq_pos_convex_span_of_mem_convexHull hρ
  have hm : ∀ i, p i ∈ s := fun i => hp ⟨i,rfl⟩
  have hd := fun i => hs (p i) (hm i)
  have hk := positive_kernel (fun i => (hd i).1) hw hsum
  have hb := support_card_bound (fun i => (hd i).normalized) ha hk
  refine ⟨α,inst,?_,hb,p,w,hm,hw,h1,hsum⟩
  by_contra! he
  simp at h1

theorem rank_one_extreme (hs : ∀ A ∈ s, Density A) (hr : ρ.rank ≤ 1)
    (hρ : ρ ∈ convexHull ℝ s) : ρ ∈ s := by
  obtain ⟨α,inst,hα,hb,p,w,hp,_,h1,he⟩ := rank_ensemble hs hρ
  have hone : Fintype.card α = 1 :=
    le_antisymm (hb.trans (by simpa using Nat.pow_le_pow_left hr 2))
      (Fintype.card_pos_iff.mpr hα)
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hone
  rw [Fintype.sum_eq_single i (fun j hj => (hj (hi j)).elim)] at h1 he
  rw [h1,one_smul] at he
  exact he ▸ hp i

end
end PartitionClasses
