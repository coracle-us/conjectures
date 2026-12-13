import CutFour.Ensemble

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutLever (cost)
open Topology

def remove {ι : Type} (C : Matrix ι ι ℂ) (x : ι → ℂ) (t : ℝ) :=
  (1-t)⁻¹ • (C - t • atom x)

theorem remove_diag {ι : Type} {C : Matrix ι ι ℂ} {x : ι → ℂ} {t : ℝ}
    (hd : ∀ i, C i i = 1) (hx : UnitPhase x) (ht : t < 1) (i : ι) :
    remove C x t i i = 1 := by
  rw [remove,Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,hd,atom_unit hx,
    Complex.real_smul,Complex.real_smul,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,inv_mul_cancel₀ (sub_pos.mpr ht).ne']

theorem recombine {C : Out} {t : ℝ} (x : Vec) (ht : t < 1) :
    t • atom x + (1-t) • remove C x t = C := by
  rw [remove,smul_inv_smul₀ (sub_pos.mpr ht).ne',add_sub_cancel]

theorem remove_mem {C : Out} {D : Five} {x : Vec} {t : ℝ} (hd : ∀ i, C i i = 1)
    (h : Completes C D) (hx : UnitPhase x) (ht : t < 1)
    (hp : (C - t • atom x).PosSemidef)
    (he : (D - t • atom (edge x)).PosSemidef) : remove C x t ∈ cut := by
  have h0 := edge_completes hx
  have hr := (inv_pos.mpr (sub_pos.mpr ht)).le
  apply (cut_iff _).2
  refine ⟨hp.smul hr,remove_diag hd hx ht,remove D (edge x) t,
    he.smul hr,remove_diag h.diag (edge_unit hx) ht,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [remove,Matrix.smul_apply,Matrix.sub_apply]
  · rw [h.e02,h0.e02]
  · rw [h.e03,h0.e03]
  · rw [h.e04,h0.e04]
  · rw [h.e12,h0.e12]
  · rw [h.e13,h0.e13]
  · rw [h.e14,h0.e14]
  · rw [h.e24,h0.e24]
  · rw [h.e34,h0.e34]

theorem pd_allows {C : Out} {D : Five} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    (h : Completes C D) (he : D.PosDef) (x : Vec) (hx : UnitPhase x) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ remove C x t ∈ cut := by
  have hq := subtract_small C (atom x) hp (CutFour.atom_psd x).isHermitian
  have hr := subtract_small D (atom (edge x)) he (CutFour.atom_psd _).isHermitian
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨t,htp,ht1,hc,he'⟩ := (ht.and (hq.and hr)).exists_gt
  exact ⟨t,htp,ht1,remove_mem hd h hx ht1 hc.posSemidef he'.posSemidef⟩

theorem rank_four {C : Out} (hp : C.PosDef) : C.rank = 4 := by
  simpa using Matrix.rank_of_det_ne_zero hp.det_pos.ne'

theorem sol {C : Out} (hp : C.PosDef) (x : Vec) : ∃ y, C *ᵥ y = x :=
  ⟨_,CutLever.inv_solve _ _ hp⟩

def weight (C : Out) (x : Vec) : ℝ := (cost C x)⁻¹

theorem weight_pos {C : Out} (hp : C.PosDef) {x : Vec} (hx : UnitPhase x) :
    0 < weight C x :=
  inv_pos.mpr (CutLever.cost_pos _ _ hp.posSemidef (phase_nonzero hx) (sol hp x))

theorem weight_lt {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    {x : Vec} (hx : UnitPhase x) : weight C x < 1 :=
  CutLever.weight_lt_one _ _ hp.posSemidef hd hx (sol hp x) (by rw [rank_four hp]; decide)

theorem before_weight {C : Out} (hp : C.PosDef) {x : Vec} (hx : UnitPhase x)
    {t : ℝ} (ht : 0 ≤ t) (ha : t < weight C x) : (C - t • atom x).PosDef := by
  have hw := weight_pos hp hx
  have hq : (C - weight C x • atom x).PosSemidef :=
    CutLever.sub_psd _ _ hp.posSemidef (phase_nonzero hx) (sol hp x)
  have hl : 0 < 1 - t / weight C x := sub_pos.mpr ((div_lt_one hw).mpr ha)
  have h := (hp.smul hl).add_posSemidef (hq.smul (div_nonneg ht hw.le))
  rw [smul_sub (t / weight C x),smul_smul,div_mul_cancel₀ _ hw.ne',
    sub_smul,one_smul] at h
  convert h using 1
  abel

end CutTorus
