import Pencils.ExtremeCriteria

/-! Relate the column-space test to the ordinary decomposition definition
of an extreme ray in a structured positive cone. -/
noncomputable section
namespace Pencils.Extreme
open Matrix
open scoped ComplexOrder

variable {K J : Type} [RCLike K] [Fintype J] [DecidableEq J]
    {M P Q : Matrix J J K} {S : Matrix J J K → Prop}

def DecompositionRay (S : Matrix J J K → Prop) (M : Matrix J J K) : Prop :=
  ∀ P Q, P.PosSemidef → Q.PosSemidef → S P → S Q → M = P + Q →
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ P = (c : K) • M ∧ Q = (d : K) • M

theorem support_of_kernel (hm : M.IsHermitian) (hp : P.IsHermitian)
    (hk : M.mulVecLin.ker ≤ P.mulVecLin.ker) : P.mulVecLin.range ≤ M.mulVecLin.range := by
  obtain ⟨A,hA⟩ := support_lift (P := M) le_rfl
  have he : P * A * M = P := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let x : J → K := Pi.single j 1
    have hx : (A * M) *ᵥ x - x ∈ M.mulVecLin.ker := by
      change M *ᵥ ((A * M) *ᵥ x - x) = 0
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc,hA,sub_self]
    have hy : P *ᵥ ((A * M) *ᵥ x - x) = 0 := hk hx
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc,sub_eq_zero] at hy
    exact hy
  have he' : M * (Aᴴ * P) = P := by
    simpa only [Matrix.conjTranspose_mul,hp.eq,hm.eq] using congrArg Matrix.conjTranspose he
  conv_lhs => rw [← he',Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem sum_support (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    P.mulVecLin.range ≤ (P+Q).mulVecLin.range := by
  apply support_of_kernel (hp.add hq).isHermitian hp.isHermitian
  intro x hx
  have he := ((hp.add hq).dotProduct_mulVec_zero_iff x).mpr hx
  rw [Matrix.add_mulVec,dotProduct_add,add_eq_zero_iff_of_nonneg (hp.dotProduct_mulVec_nonneg x)
    (hq.dotProduct_mulVec_nonneg x)] at he
  exact (hp.dotProduct_mulVec_zero_iff x).mp he.1

theorem PositiveRay.decomposition (h : PositiveRay S M) : DecompositionRay S M := by
  rintro P Q hp hq hs hs' rfl
  obtain ⟨c,hc,he⟩ := h P hp hs (sum_support hp hq)
  obtain ⟨d,hd,he'⟩ := h Q hq hs' (by rw [add_comm]; exact sum_support hq hp)
  exact ⟨c,d,hc,hd,he,he'⟩

theorem positive_step (hm : M.PosSemidef) (hp : P.PosSemidef)
    (hr : P.mulVecLin.range ≤ M.mulVecLin.range) (hne : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (M - (t : K) • P).PosSemidef ∧ (M - (t : K) • P).rank < M.rank := by
  obtain ⟨t,ht,hp',hl⟩ := rank_step hm hp.isHermitian hr hne
  refine ⟨t,?_,hp',hl⟩
  by_contra! h
  have hp'' : ((-t : ℝ) • P).PosSemidef := hp.smul (neg_nonneg.mpr h)
  have hr' : M.rank ≤ (M + (-t : ℝ) • P).rank := Submodule.finrank_mono (sum_support hm hp'')
  rw [RCLike.real_smul_eq_coe_smul (K := K),RCLike.ofReal_neg,neg_smul,← sub_eq_add_neg] at hr'
  exact (not_lt.mpr hr') hl

theorem DecompositionRay.positive (h : DecompositionRay S M) (hc : Closed S)
    (hm : M.PosSemidef) (hs : S M) : PositiveRay S M := by
  intro P hp hs' hr
  by_cases hn : P = 0
  · exact ⟨0,le_rfl,by simp [hn]⟩
  obtain ⟨t,ht,hp',_⟩ := positive_step hm hp hr hn
  have hs'' : S ((t : K) • P) := by
    have h0 : S 0 := by simpa using hc M M hs hs 1
    simpa using hc 0 P h0 hs' (-t)
  have ht' : ((t : K) • P).PosSemidef := by
    rw [← RCLike.real_smul_eq_coe_smul]
    exact hp.smul ht.le
  obtain ⟨c,_,hcn,_,he,_⟩ := h _ _ ht' hp' hs'' (hc M P hs hs' t) (add_sub_cancel _ _).symm
  refine ⟨t⁻¹ * c,mul_nonneg (inv_nonneg.mpr ht.le) hcn,?_⟩
  rw [RCLike.ofReal_mul,RCLike.ofReal_inv,← smul_smul,← he,
    inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr ht.ne')]

theorem positive_iff_decomposition (hc : Closed S) (hm : M.PosSemidef) (hs : S M) :
    PositiveRay S M ↔ DecompositionRay S M :=
  ⟨PositiveRay.decomposition,fun h ↦ h.positive hc hm hs⟩

end Pencils.Extreme
