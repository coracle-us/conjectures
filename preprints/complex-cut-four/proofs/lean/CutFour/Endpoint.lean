import CutFour.Remainder

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


/-- An endpoint on a ray starting at an arbitrary phase. -/
theorem endpoint {C : Out} (hc : C ∈ cut) (x : Vec) :
    ∃ (t : ℝ) (R : Out), 0 ≤ t ∧ t ≤ 1 ∧ R ∈ cut ∧ C = t • atom x + (1-t) • R ∧
      ∀ (u : ℝ) (S : Out), 0 ≤ u → u ≤ 1 → S ∈ cut →
        C = u • atom x + (1-u) • S → u ≤ t := by
  let L := Set.Icc (0 : ℝ) 1 ×ˢ cut
  let P := {q : ℝ × Out | C = q.1 • atom x + (1-q.1) • q.2}
  have hL : IsCompact L := isCompact_Icc.prod (compact_hull (ordinaryAtoms_compact 4))
  have hP : IsClosed P := isClosed_eq continuous_const (by fun_prop)
  have hne : Set.Nonempty (L ∩ P) :=
    ⟨(0,C),⟨⟨le_rfl,zero_le_one⟩,hc⟩,show C = (0:ℝ) • atom x + (1-(0:ℝ)) • C by simp⟩
  obtain ⟨⟨t,R⟩,⟨⟨⟨ha,hb⟩,hr⟩,he⟩,hg⟩ :=
    (hL.inter_right hP).exists_isMaxOn hne continuous_fst.continuousOn
  exact ⟨t,R,ha,hb,hr,he,fun u S ha' hb' hr' he' =>
    hg (show (u,S) ∈ L ∩ P from ⟨⟨⟨ha',hb'⟩,hr'⟩,he'⟩)⟩

def Boundary (R : Out) := ¬ ∃ D : Five, Completes R D ∧ D.PosDef

theorem endpoint_cases {C : Out} (hc : C ∈ cut) (hp : C.PosDef)
    (x : Vec) (hx : UnitPhase x) :
    remove C x (weight C x) ∈ cut ∨
    ∃ (t : ℝ) (R : Out), 0 ≤ t ∧ t < 1 ∧ R ∈ cut ∧ R.PosDef ∧ Boundary R ∧
      C = t • atom x + (1-t) • R := by
  obtain ⟨t,R,ha,hb,hr,he,hmax⟩ := endpoint hc x
  obtain ⟨hrp,hd,_⟩ := (cut_iff _).1 hr
  have hle : t ≤ weight C x := by
    have hk := (CutLever.sub_psd_iff C x hp.posSemidef (phase_nonzero hx) (sol hp x) t).mp
    apply hk
    change (C - t • atom x).PosSemidef
    rw [he,add_sub_cancel_left]
    exact hrp.smul (sub_nonneg.mpr hb)
  have ht : t < 1 := hle.trans_lt (weight_lt hp ((cut_iff _).1 hc).2.1 hx)
  have hv : remove C x t = R := by
    rw [remove,he,add_sub_cancel_left,inv_smul_smul₀ (sub_pos.mpr ht).ne']
  rcases hle.eq_or_lt with heq|hlt
  · left
    rwa [← heq,hv]
  right
  have hrpd : R.PosDef := hv ▸
    (before_weight hp hx ha hlt).smul (inv_pos.mpr (sub_pos.mpr ht))
  refine ⟨t,R,ha,ht,hr,hrpd,?_,he⟩
  rintro ⟨D,hD,hD'⟩
  obtain ⟨v,hv₀,hv₁,hv'⟩ := pd_allows hrpd hd hD hD' x hx
  have hstep := mul_pos (sub_pos.mpr ht) hv₀
  have hrem := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hv₁)
  have hi := hmax (t+(1-t)*v) _ (by linarith) (by linarith) hv'
  have hf : C = (t+(1-t)*v) • atom x + (1-(t+(1-t)*v)) • remove R x v := by
    have h' := recombine (C := R) x hv₁
    calc
      C = t • atom x + (1-t) • (v • atom x + (1-v) • remove R x v) := by rw [h',← he]
      _ = _ := by
        rw [smul_add,smul_smul,smul_smul,add_smul,show 1-(t+(1-t)*v) = (1-t)*(1-v) by ring]
        abel
  exact (not_le_of_gt (lt_add_of_pos_right _ hstep)) (hi hf)

theorem mix_rank (S T : Five) (a b : ℝ) :
    (a • S + b • T).rank ≤ S.rank + T.rank := by
  have h : LinearMap.range (a • S + b • T).mulVecLin ≤
      LinearMap.range S.mulVecLin ⊔ LinearMap.range T.mulVecLin := by
    rintro z ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
    exact Submodule.add_mem_sup ⟨a • v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩
      ⟨b • v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

end CutTorus
