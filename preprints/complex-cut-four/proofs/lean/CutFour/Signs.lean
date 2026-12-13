import CutFour.Transverse

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open Filter Topology
open CutPauli (o)

def Supported (R : Out) (y : Vec) : Prop := UnitPhase y ∧ ∃ v, R *ᵥ v = y
def signed (R : Out) (y : Vec) := o (remMat R y)
def Straddles (R : Out) : Prop := ∃ y z, Supported R y ∧ Supported R z ∧
  signed R y ≤ 0 ∧ 0 ≤ signed R z

theorem signs_of_cut {R : Out} (hr : R.rank = 3) (hc : R ∈ cut) : Straddles R := by
  have hp := ((cut_iff R).mp hc).1
  obtain ⟨K,hf,hne,w,y,hw,_,hy,hs⟩ := ensemble hc
  have ha (k : K) : Supported R (y k) :=
    ⟨hy k,CutLever.atom_mem R w y hw hs k⟩
  have hu (k : K) : 0 < weight R (y k) :=
    inv_pos.mpr (CutLever.cost_pos R (y k) hp (phase_nonzero (hy k)) (ha k).2)
  have ht : ∑ k, w k / weight R (y k) = 3 := by
    have h := CutLever.cost_sum R w y hw hs
    simpa [hr,weight,div_inv_eq_mul] using h
  have ho := CutPauli.orientation_average (G := R) w (fun k => weight R (y k)) y
    (fun k => (hu k).ne') hy ht hs
  obtain ⟨i,j,hi,hj⟩ := opposite (w := fun k => w k / weight R (y k))
      (g := fun k => signed R (y k)) (fun k => div_pos (hw k) (hu k)) ho
  exact ⟨_,_,ha i,ha j,hi,hj⟩

theorem mate_added {R C : Out} {x y : Vec} {s : ℝ} (hp : R.PosSemidef)
    (hs : 0 < s) (hc : C.PosDef) (hr : remMat C x = s • R) (hx : UnitPhase x)
    (hy : Supported R y) :
    (x,y) ∈ mates C ∧ value C (x,y) = s^3 * signed R y := by
  obtain ⟨v,hv⟩ := hy.2
  have hm : (x,y) ∈ mates C := mate_of_range hc hx hy.1
    ⟨s⁻¹ • v,by rw [hr,Matrix.smul_mulVec,Matrix.mulVec_smul,hv,smul_inv_smul₀ hs.ne']⟩
  have hw : weight C y = s * weight R y := by
    rw [← scaled_weight hp hy.2 hs,← hr]
    exact congrArg Inv.inv (mate_cost hc hm).symm
  refine ⟨hm,?_⟩
  change o (remMat C x - weight C y • atom y) = _
  rw [hr,hw,mul_smul,← smul_sub,o_scale]
  rfl

theorem cut_of_signs {R : Out} (hp : R.PosSemidef) (hd : ∀ i, R i i = 1) (hr : R.rank = 3)
    (hs : Straddles R) : R ∈ cut := by
  obtain ⟨y,z,hy,hz,hl,hu⟩ := hs
  obtain ⟨x,hx,n,hn,he⟩ := transverse hr
  have ht : Tendsto (added R x) (𝓝[>] (0:ℝ)) (𝓝 R) := by
    have hf : Continuous (added R x) := by unfold added; fun_prop
    simpa [added] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (hf.tendsto 0))
  apply (compact_hull (ordinaryAtoms_compact 4)).isClosed.mem_of_tendsto ht
  have hc : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hv : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  apply (hc.and hv).mono
  rintro t ⟨ha,hb⟩
  obtain ⟨hpd,hm⟩ := added_full hp hr hx hn he ha hb
  have hs := sub_pos.mpr hb
  obtain ⟨hmy,hvy⟩ := mate_added hp hs hpd hm hx hy
  obtain ⟨hmz,hvz⟩ := mate_added hp hs hpd hm hx hz
  have hi : (0:ℝ) ∈ Set.Icc (value (added R x t) (x,y)) (value (added R x t) (x,z)) := by
    rw [hvy,hvz]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (pow_pos hs 3).le hl,
      mul_nonneg (pow_pos hs 3).le hu⟩
  obtain ⟨q,hq,h0⟩ := (mates_connected hpd (added_diag hd hx t)).isPreconnected.intermediate_value
    hmy hmz (value_cont hpd) hi
  exact (four_iff _).mpr (four_of_zero hpd (added_diag hd hx t) hq h0)

/-- A rank-three point is in the phase body iff the residual orientation
takes both weak signs on phases in its range. -/
theorem rank_three_test {R : Out} (hp : R.PosSemidef) (hd : ∀ i, R i i = 1) (hr : R.rank = 3) :
    R ∈ convexHull ℝ (ordinaryAtoms 4) ↔ Straddles R :=
  ⟨signs_of_cut hr,cut_of_signs hp hd hr⟩

end CutTorus
