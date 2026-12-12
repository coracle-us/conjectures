import PairAnchor

/-! # The remaining all-pair rank-one case -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise
namespace WBBoundary.Production
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {q i j : ι}

variable {S : Finset ι} {P : Mat S} {k : ι} {e : Others q ≃ Levels S}

open scoped Classical
variable {π : Setoid ι} {f : ι → ι} {y : ι → Local S}

theorem row_unit {δ : Type} [Fintype δ] [DecidableEq δ] (s : δ) :
    ‖rowVector (1 : Mat δ) s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq,rowVector,Matrix.one_apply,apply_ite norm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] in
theorem gram_scalar {u : Local β} (hu : ‖u‖ = 1) (v : ι → ℂ) :
    gramOf (fun i => v i • u) = gramOf v := by
  ext i j
  rw [gramOf,gramOf,Matrix.of_apply,Matrix.of_apply,inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow,mul_one,RCLike.inner_apply,mul_comm]

def adjusted (i j : ι) (v : ι → ℂ) (k : ι) :=
  v k + (if k = i then v j else 0) - (if k = j then v j else 0)

theorem paired_rank_one (e : Others q ≃ Levels S) (hf : Partners π S f)
    (hS : S = {i,j}) (hij : Quotient.mk π j = Quotient.mk π i) (hne : i ≠ j)
    (v : ι → ℂ) (hv : ∑ k, v k = 0) (hadd : v i + v j ≠ 0) :
    Makes (Levels S) {π} (gramOf v) := by
  let a : S := ⟨i,by simp [hS]⟩
  let u := rowVector (1 : Mat S) a
  let y := fun k => adjusted i j v k • u
  have hsum : ∑ k, y k = 0 := by
    rw [show (∑ k, y k) = (∑ k, adjusted i j v k) • u from (Finset.sum_smul ..).symm]
    simp [adjusted,Finset.sum_add_distrib,Finset.sum_sub_distrib,hv]
  have hpar : ∀ s : S, ∃ c : ℂ, y s = c • rowVector (1 : Mat S) s := by
    intro s
    have hs : s.val = i ∨ s.val = j := by simpa [hS] using s.property
    rcases hs with hi|hj
    · have : s = a := Subtype.ext hi
      subst s
      exact ⟨_,rfl⟩
    exact ⟨0,by simp [y,adjusted,hj,hne.symm]⟩
  let R := 1 + ∑ k, ‖y k‖
  have hp : ∀ s : S, ‖rowVector (1 : Mat S) s‖ ≤ R := by
    intro s
    rw [row_unit]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have hy : ∀ k, ‖y k‖ ≤ R := fun k =>
    (single_le_sum (s := univ) (f := fun l => ‖y l‖) (fun _ _ => norm_nonneg _) (mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨x,hx,he,_⟩ := prescribed e hf (by rw [Matrix.det_one]; exact one_ne_zero)
    hsum hpar hp hy
  have hi : amplitude e i x = (v i + v j) • coordinate S u := by
    rw [he]; simp [y,adjusted,hne]
  have hj : amplitude e j x = 0 := by rw [he]; simp [y,adjusted,hne.symm]
  have ho : ∀ k, k ≠ i → k ≠ j → amplitude e k x = v k • coordinate S u := by
    intro k hki hkj
    rw [he]; simp [y,adjusted,hki,hkj]
  obtain ⟨w,hw,hwe⟩ := split_pair e hij hne hx (coordinate S u) hadd hi hj ho
  refine ⟨proj w,PointedCone.subset_hull ⟨π,Set.mem_singleton _,w,hw,rfl⟩,?_⟩
  simp only [Y_amplitude e w,hwe]
  exact gram_scalar ((coord_norm u).trans (row_unit _)) v

end WBBoundary.Production
#print axioms WBBoundary.Production.Y_amplitude
#print axioms WBBoundary.Production.simple_amplitude
#print axioms WBBoundary.Production.built_blocks
#print axioms WBBoundary.Production.prescribed
#print axioms WBBoundary.Production.gram_production
#print axioms WBBoundary.Production.discrete_production
#print axioms WBBoundary.Production.paired_rank_one
