import CutFour.Leverage
import CutFour.Dominance
import CutFour.Polygon
import CutFour.Pauli

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutLever (cost)
open CutPauli (o)

/-- Both phases vary. A single fiber need not be connected. -/
def mates (C : Out) : Set (Vec × Vec) :=
  {p | UnitPhase p.1 ∧ UnitPhase p.2 ∧ star (C⁻¹ *ᵥ p.1) ⬝ᵥ p.2 = 0}

theorem mates_connected {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1) :
    IsConnected (mates C) :=
  CutPolygon.connected_pairs _
    (fun x hx => (CutPolygon.polygon_iff _).2
      (CutDominance.polygon_bound C C⁻¹ hp hd rfl x hx))
    (CutDominance.no_fixed_shortest C C⁻¹ hp hd rfl CutPolygon.polygon_iff)

def remMat (C : Out) (x : Vec) := C - weight C x • atom x

/-- For a continuously varying numerical test use the cost of both vectors
in the *original* matrix. It agrees with the second cost for mates. -/
def value (C : Out) (p : Vec × Vec) :=
  o (remMat C p.1 - weight C p.2 • atom p.2)

theorem mate_of_range {C : Out} (hp : C.PosDef)
    {x y : Vec} (hx : UnitPhase x) (hy : UnitPhase y)
    (hm : ∃ v, (remMat C x) *ᵥ v = y) : (x,y) ∈ mates C := by
  refine ⟨hx,hy,?_⟩
  obtain ⟨v,hv⟩ := hm
  have hR : (remMat C x).PosSemidef :=
    CutLever.sub_psd C x hp.posSemidef (phase_nonzero hx) (sol hp x)
  have hz : remMat C x *ᵥ C⁻¹ *ᵥ x = 0 :=
    CutLever.sub_annihilates _ _ hp.posSemidef (phase_nonzero hx) (CutLever.inv_solve C x hp)
  change star (C⁻¹ *ᵥ x) ⬝ᵥ y = 0
  rw [← hv,← CutLever.dot_swap hR.isHermitian,hz, star_zero,zero_dotProduct]

theorem cost_cont (C : Out) : Continuous (cost C) := by
  unfold CutLever.cost dotProduct Matrix.mulVec
  fun_prop

theorem weight_cont {C : Out} (hp : C.PosDef) {x : Vec} (hx : UnitPhase x) :
    ContinuousAt (weight C) x :=
  (cost_cont C).continuousAt.inv₀
    (CutLever.cost_pos _ _ hp.posSemidef (phase_nonzero hx) (sol hp x)).ne'

theorem atom_cont : Continuous (atom : Vec → Out) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun u : Vec => u i * star (u j))
  fun_prop

theorem orientation_cont : Continuous (o : Out → ℝ) := by unfold o; fun_prop

theorem value_cont {C : Out} (hp : C.PosDef) : ContinuousOn (value C) (mates C) := by
  intro p h
  have ha : ContinuousAt (fun q : Vec × Vec => weight C q.1) p :=
    (weight_cont hp h.1).comp continuousAt_fst
  have hb : ContinuousAt (fun q : Vec × Vec => weight C q.2) p :=
    (weight_cont hp h.2.1).comp continuousAt_snd
  have hu := atom_cont.comp (continuous_fst (Y := Vec))
  have hv := atom_cont.comp (continuous_snd (X := Vec))
  exact (orientation_cont.continuousAt.comp
    ((continuousAt_const.sub (ha.smul hu.continuousAt)).sub
      (hb.smul hv.continuousAt))).continuousWithinAt

theorem unnormalize {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    {x : Vec} (hx : UnitPhase x) (hm : remove C x (weight C x) ∈ cut) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (w : K → ℝ) (y : K → Vec),
      (∀ i, 0 < w i) ∧ (∀ i, UnitPhase (y i)) ∧
      remMat C x = ∑ i, w i • atom (y i) := by
  obtain ⟨K,hK,hne,p,v,hw,_,hv,he⟩ := ensemble hm
  have hlt := sub_pos.mpr (weight_lt hp hd hx)
  refine ⟨K,hK,hne,fun i => (1-weight C x) * p i,v,
    fun i => mul_pos hlt (hw i),hv,?_⟩
  conv_rhs => enter [2,i];rw [mul_smul]
  rw [← Finset.smul_sum, ← he, remove,smul_inv_smul₀ hlt.ne']
  rfl

end CutTorus
