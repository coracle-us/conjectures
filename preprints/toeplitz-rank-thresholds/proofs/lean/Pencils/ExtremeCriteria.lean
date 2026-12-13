import Pencils.ExtremeDescent

/-! Structured positive and Hermitian directions, at arbitrary rank.
For a linear set of matrices, absence of a nonzero lower-rank positive
matrix on the same support is equivalent to both rigidity conditions. -/
noncomputable section
namespace Pencils.Extreme
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]
    {M P : Matrix J J K} {S : Matrix J J K → Prop}

def PositiveRay (S : Matrix J J K → Prop) (M : Matrix J J K) : Prop :=
  ∀ P, P.PosSemidef → S P → P.mulVecLin.range ≤ M.mulVecLin.range →
    ∃ c : ℝ, 0 ≤ c ∧ P = (c : K) • M

def HermitianRay (S : Matrix J J K → Prop) (M : Matrix J J K) : Prop :=
  ∀ P, P.IsHermitian → S P → P.mulVecLin.range ≤ M.mulVecLin.range →
    ∃ c : ℝ, P = (c : K) • M

def Minimal (S : Matrix J J K → Prop) (M : Matrix J J K) : Prop :=
  ∀ P, P.PosSemidef → S P → P.mulVecLin.range ≤ M.mulVecLin.range →
    P.rank < M.rank → P = 0

def Closed (S : Matrix J J K → Prop) : Prop :=
  ∀ M P, S M → S P → ∀ t : ℝ, S (M - (t : K) • P)

omit [DecidableEq J] in
theorem HermitianRay.positive (h : HermitianRay S M) (hm : M.PosSemidef) : PositiveRay S M :=
  fun P hp hs hr ↦ nonnegative_factor hm hp (h P hp.isHermitian hs hr)

omit [DecidableEq J] in
theorem PositiveRay.minimal (h : PositiveRay S M) : Minimal S M := by
  intro P hp hs hr hl
  obtain ⟨c,_,he⟩ := h P hp hs hr
  by_cases hc : (c : K) = 0
  · rw [he,hc,zero_smul]
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)] at hl
  exact (lt_irrefl _ hl).elim

theorem Minimal.hermitian (h : Minimal S M) (hc : Closed S) (hm : M.PosSemidef)
    (hs : S M) : HermitianRay S M := by
  intro P hp hs' hr
  by_contra hn
  obtain ⟨t,_,hp',hne,hl,hr'⟩ := descent hm hp hr hn
  exact hne (h _ hp' (hc _ _ hs hs' t) hr' hl)

theorem positive_iff_hermitian (hc : Closed S) (hm : M.PosSemidef) (hs : S M) :
    PositiveRay S M ↔ HermitianRay S M :=
  ⟨fun h ↦ h.minimal.hermitian hc hm hs,fun h ↦ h.positive hm⟩

theorem positive_iff_minimal (hc : Closed S) (hm : M.PosSemidef) (hs : S M) :
    PositiveRay S M ↔ Minimal S M :=
  ⟨PositiveRay.minimal,fun h ↦ (h.hermitian hc hm hs).positive hm⟩

omit [DecidableEq J] in
theorem Minimal.no_atom (h : Minimal S M) (hr : 1 < M.rank)
    {w : J → K} (hw : w ≠ 0) (hS : S (vecMulVec w (star w))) (hmem : w ∈ M.mulVecLin.range) :
    False := by
  have hin : (vecMulVec w (star w)).mulVecLin.range ≤ M.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    rw [Matrix.mulVecLin_apply,Reduction.vec_action]
    exact M.mulVecLin.range.smul_mem _ hmem
  have hz := h _ (posSemidef_vecMulVec_self_star w) hS hin ((rank_vecMulVec_le _ _).trans_lt hr)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have he : w i * star (w i) = 0 := congrFun (congrFun hz i) i
  exact mul_ne_zero hi (star_ne_zero.mpr hi) he

end Pencils.Extreme
