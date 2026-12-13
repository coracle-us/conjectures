import Pencils.ExposedProjection

/-! A positive projector exposes a supported ray in the structured cone.
The trace-one section has a unique minimizer. -/
noncomputable section
namespace Pencils.Exposure
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]

structure Certificate (S : Matrix J J K → Prop) (M Q W : Matrix J J K) : Prop where
  gram : W = Qᴴ * Q
  equal : W = Q
  hermitian : Qᴴ = Q
  idempotent : Q * Q = Q
  kernel : Q.mulVecLin.ker = M.mulVecLin.range
  positive : W.PosSemidef
  rank : W.rank + M.rank = Fintype.card J
  annihilates : W * M = 0
  zero : pairing W M = 0
  nonnegative : ∀ P, P.PosSemidef → 0 ≤ pairing W P
  support : ∀ P, P.PosSemidef → (pairing W P = 0 ↔ P.mulVecLin.range ≤ M.mulVecLin.range)
  ray : ∀ P, P.PosSemidef → S P → (pairing W P = 0 ↔ ∃ c : ℝ, 0 ≤ c ∧ P = (c : K) • M)

variable {S : Matrix J J K → Prop} {M Q W : Matrix J J K}

theorem exists_certificate (h : Extreme.PositiveRay S M) :
    ∃ Q W, Certificate S M Q W := by
  obtain ⟨Q,hq,hi,hz,hk⟩ := projection M
  have he : Q = Qᴴ * Q := by rw [hq,hi]
  have hs (P : Matrix J J K) (hp : P.PosSemidef) :
      pairing Q P = 0 ↔ P.mulVecLin.range ≤ M.mulVecLin.range := by
    rw [he,pairing_zero Q hp,annihilator_iff hk]
  refine ⟨Q,Q,he,rfl,hq,hi,hk,?_,projection_rank hk,hz,?_,?_,hs,?_⟩
  · rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [pairing_apply,hz,Matrix.trace_zero,map_zero]
  · intro P hp
    rw [he]
    exact pairing_nonneg Q hp
  · intro P hp hP
    refine ⟨fun hv ↦ h P hp hP ((hs P hp).mp hv),?_⟩
    rintro ⟨c,_,rfl⟩
    rw [pairing_apply,Matrix.mul_smul,hz,smul_zero,Matrix.trace_zero,map_zero]

omit [DecidableEq J] in
theorem Certificate.strict (h : Certificate S M Q W) {w : J → K}
    (hw : w ∉ M.mulVecLin.range) : 0 < pairing W (vecMulVec w (star w)) := by
  refine lt_of_le_of_ne (h.nonnegative _ (Matrix.posSemidef_vecMulVec_self_star w)) ?_
  intro he
  apply hw
  rw [← h.kernel,LinearMap.mem_ker,Matrix.mulVecLin_apply,← pairing_outer_zero,h.gram.symm]
  exact he.symm

omit [DecidableEq J] in
theorem Certificate.fixed_trace (h : Certificate S M Q W) (hm : M.trace ≠ 0)
    {P : Matrix J J K} (hp : P.PosSemidef) (hs : S P) (ht : P.trace = M.trace) :
    pairing W P = 0 ↔ P = M := by
  constructor
  · intro he
    obtain ⟨c,_,rfl⟩ := (h.ray _ hp hs).mp he
    rw [Matrix.trace_smul,smul_eq_mul] at ht
    have hc : (c : K) = 1 := mul_right_cancel₀ hm (ht.trans (one_mul M.trace).symm)
    rw [hc,one_smul]
  · exact fun he ↦ he.symm ▸ h.zero

end Pencils.Exposure
