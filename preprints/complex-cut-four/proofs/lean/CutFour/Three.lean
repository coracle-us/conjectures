import CutFour.Signs

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutLever (cost)
open CutPolygon (fiber order)

def ThreeTerms (C : Out) : Prop := ∃ (w : Fin 3 → ℝ) (u : Fin 3 → Vec),
    (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ (∀ k, UnitPhase (u k)) ∧
    C = ∑ k, w k • atom (u k)

theorem three_of_zero {R : Out} (hp : R.PosSemidef) (hd : ∀ i, R i i = 1)
    (hr : R.rank = 3) {y : Vec} (hy : Supported R y) (hz : signed R y = 0) :
    ThreeTerms R := by
  let t := weight R y
  have ht : 0 < t := inv_pos.mpr (CutLever.cost_pos R y hp (phase_nonzero hy.1) hy.2)
  have hm : (remMat R y).PosSemidef :=
    CutLever.sub_psd R y hp (phase_nonzero hy.1) hy.2
  have hn : (remMat R y).rank = 2 := by
    rw [remMat,weight,atom,CutLever.sub_rank R y hp (phase_nonzero hy.1) hy.2,hr]
  have hi (i : Fin 4) : remMat R y i i = ((1-t:ℝ) : ℂ) := by
    simp [remMat,t,hd,atom_unit hy.1,Complex.real_smul]
  obtain ⟨a,b,u,v,ha,hb,hs,hu,hv,he⟩ := CutPauli.positive_two_phase hm hn hi hz
  refine ⟨![t,a,b],![y,u,v],?_,?_,?_,?_⟩
  · intro k;fin_cases k
    · exact ht
    · exact ha
    · exact hb
  · rw [Fin.sum_univ_three]
    change t+a+b=1
    linarith only [hs]
  · intro k;fin_cases k
    · exact hy.1
    · exact hu
    · exact hv
  · rw [Fin.sum_univ_three]
    change R = t • atom y + a • atom u + b • atom v
    rw [add_assoc,← show R-t • atom y = a • atom u+b • atom v from he]
    abel

theorem zero_of_three {R : Out} (hp : R.PosSemidef) (hr : R.rank = 3)
    (ht : ThreeTerms R) : ∃ y, Supported R y ∧ signed R y = 0 := by
  obtain ⟨w,u,hw,_,hu,he⟩ := ht
  have hm (k : Fin 3) : Supported R (u k) := ⟨hu k,CutLever.atom_mem R w u hw he k⟩
  have ha (k : Fin 3) : (w k • atom (u k)).PosSemidef :=
    (CutFour.atom_psd _).smul (hw k).le
  have hcost (k : Fin 3) : w k * cost R (u k) ≤ 1 := by
    have hp' := CutLever.cost_pos R _ hp (phase_nonzero (hu k)) (hm k).2
    rw [← le_div_iff₀ hp',one_div]
    apply (CutLever.sub_psd_iff R _ hp (phase_nonzero (hu k)) (hm k).2 (w k)).mp
    change (R-w k • atom (u k)).PosSemidef
    rw [he,← Finset.add_sum_erase _ _ (Finset.mem_univ k),add_sub_cancel_left]
    exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ =>
      Matrix.nonneg_iff_posSemidef.mpr (ha i))
  have h := CutLever.cost_sum R w u hw he
  rw [hr,Fin.sum_univ_three,Nat.cast_ofNat] at h
  have heq : w 0 * cost R (u 0) = 1 := by linarith only [h,hcost 1,hcost 2,hcost 0]
  have hw' : weight R (u 0) = w 0 := (eq_inv_of_mul_eq_one_left heq).symm
  refine ⟨_,hm 0,CutPauli.orientation_zero_of_two_phase (hw 1).le (hw 2).le (hu 1) (hu 2) ?_⟩
  rw [remMat,hw',he,Fin.sum_univ_three]
  change _ = w 1 • atom (u 1) + w 2 • atom (u 2)
  abel

theorem length_three_iff {R : Out} (hp : R.PosSemidef) (hd : ∀ i, R i i = 1) (hr : R.rank = 3) :
    ThreeTerms R ↔ ∃ y, Supported R y ∧ signed R y = 0 :=
  ⟨zero_of_three hp hr,fun ⟨_,hy,hz⟩ => three_of_zero hp hd hr hy hz⟩

theorem fiber_eq {R : Out} {p : Vec} (hp : R.PosSemidef) (hr : R.rank = 3)
    (hne : p ≠ 0) (hk : R *ᵥ p = 0) : {x | Supported R x} = CutPolygon.fiber p := by
  let L := dotProductEquiv ℂ (Fin 4) (star p)
  have hn : L ≠ 0 :=
    (map_ne_zero_iff _ (dotProductEquiv ℂ (Fin 4)).injective).mpr (star_ne_zero.mpr hne)
  have he : R.mulVecLin.range = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      change star p ⬝ᵥ R *ᵥ v = 0
      rw [← CutLever.dot_swap hp.isHermitian,hk,star_zero,zero_dotProduct]
    · have hf := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hn),
        finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hf
      unfold Matrix.rank at hr
      omega
  ext x
  change (UnitPhase x ∧ x ∈ R.mulVecLin.range) ↔ (UnitPhase x ∧ star p ⬝ᵥ x = 0)
  rw [he]
  exact Iff.rfl

theorem length_three_connected {R : Out} {p : Vec} (hr : R.rank = 3)
    (hc : R ∈ cut) (hne : p ≠ 0) (hk : R *ᵥ p = 0)
    (hl : ‖p (order p 1)‖ + ‖p (order p 2)‖ ≤ ‖p (order p 0)‖ + ‖p (order p 3)‖) :
    ThreeTerms R := by
  obtain ⟨hp,hd,_⟩ := (cut_iff _).mp hc
  have hi : IsPreconnected {x | Supported R x} := by
    rw [fiber_eq hp hr hne hk]
    exact of_not_not (fun hn => hl.not_gt ((CutPolygon.disconnected_iff p).mp hn))
  have hv : ContinuousOn (signed R) {x | Supported R x} := by
    have hw : ContinuousOn (weight R) {x | Supported R x} := by
      intro y hy
      exact ((cost_cont R).continuousAt.inv₀
        (CutLever.cost_pos R _ hp (phase_nonzero hy.1) hy.2).ne').continuousWithinAt
    exact orientation_cont.comp_continuousOn (continuousOn_const.sub (hw.smul atom_cont.continuousOn))
  obtain ⟨y,z,hy,hz,ha,hb⟩ := signs_of_cut hr hc
  obtain ⟨u,hu,h0⟩ := hi.intermediate_value (a := y) (b := z) hy hz hv
    (show (0:ℝ) ∈ Set.Icc (signed R y) (signed R z) from ⟨ha,hb⟩)
  exact three_of_zero hp hd hr hu h0

end CutTorus
