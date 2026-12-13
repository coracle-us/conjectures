import CutFour.ShortModel
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
Adapted from this repository's `applications-lean/PhaseHullPerturb.lean`,
`PhaseHullExtreme.lean` and `PhaseHullElliptope.lean`. We use the local spanning
Gram realization to obtain the full factor directly.

A Hermitian perturbation can be normalized by its operator norm. An
extreme correlation matrix admits no nonzero perturbation invisible
to the diagonal constraints.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder

abbrev Gram (J : Type) := Matrix J J ℂ
abbrev RealMat (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

def elliptope (ι : Type) : Set (Gram ι) :=
  {M | M.PosSemidef ∧ ∀ i, M i i = 1}


lemma convex_elliptope (ι : Type) : Convex ℝ (elliptope ι) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb),fun i => ?_⟩
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,hX.2,hY.2,← add_smul,hab,one_smul]

variable {q : ℕ} {ι : Type}

open scoped Matrix.Norms.L2Operator in
lemma perturb_interval {H : Gram (Fin q)} (hh : H.IsHermitian) (hn : H ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (1 + t • H).PosSemidef ∧ (1 - t • H).PosSemidef := by
  let t : ℝ := ‖H‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hu : ‖t • H‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have hs : IsSelfAdjoint (t • H) := (hh.smul (by simp [isSelfAdjoint_iff])).isSelfAdjoint
  have hl := hs.neg_algebraMap_norm_le_self
  have hr := hs.le_algebraMap_norm_self
  rw [hu,map_one] at hl hr
  refine ⟨t,ht,Matrix.nonneg_iff_posSemidef.mp ?_,Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hr)⟩
  have h := add_le_add_left hl (1 : Gram (Fin q))
  simpa only [add_neg_cancel,neg_add_cancel,add_comm] using h

lemma zero_re_entries {D : Gram ι} (h : D.IsHermitian) (h₀ : ∀ i, (D i i).re = 0) :
    ∀ i, D i i = 0 := by
  intro i
  have hh : ((D i i).re : ℂ) = D i i := congrFun h.coe_re_diag i
  rw [← hh,h₀,Complex.ofReal_zero]

lemma perturb_segment (M D : Gram ι) :
    M ∈ openSegment ℝ (M+D) (M-D) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  module

theorem invisible_direction [Fintype ι] {A : Matrix (Fin q) ι ℂ}
    (he : Aᴴ*A ∈ (elliptope ι).extremePoints ℝ)
    {H : Gram (Fin q)} (hh : H.IsHermitian) (hz : ∀ i, (Aᴴ*H*A) i i = 0) :
    Aᴴ*H*A = 0 := by
  by_cases hn : H = 0
  · simp [hn]
  obtain ⟨t,ht,hp,hm⟩ := perturb_interval hh hn
  have hd := he.1.2
  have hp' : Aᴴ*A + t • (Aᴴ*H*A) ∈ elliptope ι := by
    constructor
    · simpa only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
        using hp.conjTranspose_mul_mul_same A
    · intro i
      rw [Matrix.add_apply,Matrix.smul_apply,hz,smul_zero,add_zero,hd]
  have hm' : Aᴴ*A - t • (Aᴴ*H*A) ∈ elliptope ι := by
    constructor
    · simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
        using hm.conjTranspose_mul_mul_same A
    · intro i
      rw [Matrix.sub_apply,Matrix.smul_apply,hz,smul_zero,sub_zero,hd]
  have h₀ := he.2 hp' hm' (perturb_segment _ _)
  exact (smul_eq_zero.mp (add_left_cancel (h₀.trans (add_zero _).symm))).resolve_left ht.ne'

open Module

variable [Fintype ι]

def direction (q : ℕ) : RealMat q →ₗ[ℝ] Gram (Fin q) where
  toFun Z := Matrix.of fun i j => (⟨Z i j + Z j i,Z i j - Z j i⟩:ℂ)
  map_add' := by
    intro Z W
    ext i j : 1
    apply Complex.ext <;> simp <;> ring
  map_smul' := by
    intro t Z
    ext i j : 1
    apply Complex.ext <;> simp <;> ring

lemma direction_hermitian (Z : RealMat q) : (direction q Z).IsHermitian := by
  apply Matrix.ext
  intro i j
  apply Complex.ext <;> simp [direction]
  ring

lemma direction_zero {Z : RealMat q} (h : direction q Z = 0) : Z = 0 := by
  ext i j
  have hr : Z i j + Z j i = 0 := congrArg (fun M : Gram (Fin q) => (M i j).re) h
  have hi : Z i j - Z j i = 0 := congrArg (fun M : Gram (Fin q) => (M i j).im) h
  rw [Matrix.zero_apply]
  linarith

def readDirection (A : Matrix (Fin q) ι ℂ) : RealMat q →ₗ[ℝ] (ι → ℝ) where
  toFun Z i := ((Aᴴ * direction q Z * A) i i).re
  map_add' := by
    intro Z W
    funext i
    simp only [map_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Complex.add_re,Pi.add_apply]
  map_smul' := by
    intro t Z
    funext i
    simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Complex.smul_re,
      Pi.smul_apply,RingHom.id_apply]

lemma full_factor {M : Gram ι} (hM : M ∈ elliptope ι) (hr : M.rank = q) :
    ∃ A : Matrix (Fin q) ι ℂ, Aᴴ*A = M ∧ A.rank = q := by
  classical
  obtain ⟨W, g, hW, hg⟩ := gram_space M hM.1
  have hd := gram_rank g M hg
  rw [hW, finrank_top, hr] at hd
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hd)
  let A := Matrix.of fun i j => b.repr (g j) i
  have h : Aᴴ * A = M := (Matrix.gram_eq_conjTranspose_mul b g).symm.trans (Matrix.ext hg)
  exact ⟨A,h,by rw [← Matrix.rank_conjTranspose_mul_self A,h,hr]⟩

lemma full_right_inverse {A : Matrix (Fin q) ι ℂ} (hr : A.rank = q) :
    ∃ B : Matrix ι (Fin q) ℂ, A*B = 1 := by
  have h : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_fin]
    exact hr
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp (LinearMap.range_eq_top.mp h)

lemma conjugate_injective_zero {A : Matrix (Fin q) ι ℂ} (hr : A.rank = q)
    {H : Gram (Fin q)} (hz : Aᴴ*H*A = 0) : H = 0 := by
  obtain ⟨B,hB⟩ := full_right_inverse hr
  calc
    H = (A*B)ᴴ * H * (A*B) := by rw [hB,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    _ = Bᴴ * (Aᴴ*H*A) * B := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 0 := by rw [hz,Matrix.mul_zero,Matrix.zero_mul]

theorem diagonal_injective {A : Matrix (Fin q) ι ℂ} (hr : A.rank = q)
    (he : Aᴴ*A ∈ (elliptope ι).extremePoints ℝ) : Function.Injective (readDirection A) := by
  rw [injective_iff_map_eq_zero]
  intro Z hZ
  have h₀ : ∀ i, ((Aᴴ*direction q Z*A) i i).re = 0 := fun i => congrFun hZ i
  have hh := direction_hermitian Z
  have hz := zero_re_entries (Matrix.isHermitian_conjTranspose_mul_mul A hh) h₀
  exact direction_zero (conjugate_injective_zero hr (invisible_direction he hh hz))

theorem extreme_rank {M : Gram ι} (he : M ∈ (elliptope ι).extremePoints ℝ) :
    M.rank^2 ≤ Fintype.card ι := by
  obtain ⟨A,hA,hr⟩ := full_factor he.1 rfl
  have he' : Aᴴ*A ∈ (elliptope ι).extremePoints ℝ := hA.symm ▸ he
  have hi := LinearMap.finrank_le_finrank_of_injective (diagonal_injective hr he')
  simpa [RealMat,finrank_matrix,finrank_pi,sq] using hi

end
end CutShort
