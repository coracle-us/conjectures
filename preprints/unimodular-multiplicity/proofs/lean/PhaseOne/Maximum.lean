import PhaseOne.Upper

/-! # Two-sided bounds for the maximum at every degree -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PhaseOne

variable {m n : ℕ} {p q : ℕ → ℂ}

open Polynomial

def Admissible (d : ℕ) (F : ℂ[X]) : Prop :=
  F.natDegree = d ∧ ∀ j ≤ d, ‖F.coeff j‖ = 1

/-- A maximum is attained for every degree. The strict inequalities bound its square
from above and its successor's square from below, uniformly in the degree. -/
theorem optimal_order (d : ℕ) :
    ∃ M : ℕ, (∃ F : ℂ[X], Admissible d F ∧ F.rootMultiplicity 1 = M) ∧
      (∀ G : ℂ[X], Admissible d G → G.rootMultiplicity 1 ≤ M) ∧
      M^2 < 6*(d+1) ∧ d+1 < 32*(M+1)^2 ∧
      (32 ≤ d+1 → d+1 < 128*M^2) := by
  classical
  let S := (range (6*(d+1))).filter
    (fun k ↦ ∃ F : ℂ[X], Admissible d F ∧ F.rootMultiplicity 1 = k)
  have hmem (F : ℂ[X]) (hF : Admissible d F) : F.rootMultiplicity 1 ∈ S := by
    obtain ⟨he,hf⟩ := hF
    have ht := multiplicity_upper F (by rw [he]; exact hf)
    rw [he] at ht
    have hl : F.rootMultiplicity 1 < 6*(d+1) := by nlinarith
    exact mem_filter.mpr ⟨mem_range.mpr hl,F,⟨he,hf⟩,rfl⟩
  have hlower (k : ℕ) (hk : 32*k^2 ≤ d+1) : ∃ j ∈ S, k ≤ j := by
    obtain ⟨F,_,he,hf,_,ht⟩ := multiplicity_at_one k d hk
    exact ⟨_,hmem F ⟨he,fun i hi ↦ (hf i hi).1⟩,ht⟩
  obtain ⟨j,hj,_⟩ := hlower 0 (by simp)
  let M := S.max' ⟨j,hj⟩
  obtain ⟨F,hF,hFM⟩ := (mem_filter.mp (show M ∈ S from max'_mem S _)).2
  have hm : d+1 < 32*(M+1)^2 := by
    by_contra! hc
    obtain ⟨r,hr,h⟩ := hlower (M+1) hc
    exact Nat.not_succ_le_self M (h.trans (le_max' S _ hr))
  have hu := multiplicity_upper F (by rw [hF.1]; exact hF.2)
  rw [hF.1,hFM] at hu
  refine ⟨M,⟨F,hF,hFM⟩,fun G hG ↦ le_max' S _ (hmem G hG),hu,hm,?_⟩
  intro hd
  have hn : 1 ≤ M := by
    by_contra! h
    have hz : M = 0 := by omega
    rw [hz] at hm
    norm_num at hm
    omega
  exact hm.trans_le (by nlinarith [Nat.mul_le_mul hn hn,Nat.mul_le_mul_right M hn])

end PhaseOne
