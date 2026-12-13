import CutFour.Mates

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutLever (cost)
open CutPauli (o)

theorem opposite {K : Type} [Fintype K] [Nonempty K] {w g : K → ℝ}
    (hw : ∀ k, 0 < w k) (he : ∑ k, w k * g k = 0) :
    ∃ i j, g i ≤ 0 ∧ 0 ≤ g j := by
  have hl : ∃ k, g k ≤ 0 := by
    by_contra! h
    exact (Finset.sum_pos (fun k _ => mul_pos (hw k) (h k)) Finset.univ_nonempty).ne' he
  have hr : ∃ k, 0 ≤ g k := by
    by_contra! h
    exact (Finset.sum_neg (fun k _ => mul_neg_of_pos_of_neg (hw k) (h k))
      Finset.univ_nonempty).ne he
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  exact ⟨i,j,hi,hj⟩


theorem mate_cost {C : Out} (hp : C.PosDef) {x y : Vec} (h : (x,y) ∈ mates C) :
    cost (remMat C x) y = cost C y :=
  (CutLever.second_step C x y hp (phase_nonzero h.1) (phase_nonzero h.2.1) h.2.2).2

theorem rem_rank {C : Out} (hp : C.PosDef) {x : Vec} (hx : UnitPhase x) :
    (remMat C x).rank = 3 := by
  have h := CutLever.sub_rank C x hp.posSemidef (phase_nonzero hx) (sol hp x)
  rw [rank_four hp] at h
  exact h

theorem rem_sum {K : Type} [Fintype K] {C : Out} (hp : C.PosDef)
    {x : Vec} (hx : UnitPhase x) (w : K → ℝ) (y : K → Vec)
    (hw : ∀ k, 0 < w k) (hs : remMat C x = ∑ k, w k • atom (y k))
    (ha : ∀ k, (x,y k) ∈ mates C) : ∑ k, w k / weight C (y k) = 3 := by
  have hv := CutLever.cost_sum (remMat C x) w y hw hs
  rw [rem_rank hp hx, Nat.cast_ofNat] at hv
  apply Eq.trans _ hv
  apply Finset.sum_congr rfl
  intro k _
  rw [weight, div_inv_eq_mul, mate_cost hp (ha k)]

theorem mate_sum {K : Type} [Fintype K] {C : Out} (hp : C.PosDef)
    {x : Vec} (hx : UnitPhase x) (w : K → ℝ) (y : K → Vec)
    (hw : ∀ k, 0 < w k) (hs : remMat C x = ∑ k, w k • atom (y k))
    (ha : ∀ k, (x,y k) ∈ mates C) :
    ∑ k, (w k / weight C (y k)) * value C (x,y k) = 0 := by
  have ht := rem_sum hp hx w y hw hs ha
  exact CutPauli.orientation_average (G := remMat C x) w (fun k => weight C (y k)) y
    (fun k => (weight_pos hp (ha k).2.1).ne') (fun k => (ha k).2.1) ht hs

theorem mates_opposite {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    (hm : Removable C) :
    ∃ p ∈ mates C, ∃ q ∈ mates C, value C p ≤ 0 ∧ 0 ≤ value C q := by
  obtain ⟨x,hx,hrem⟩ := hm
  obtain ⟨K,hf,hne,w,y,hw,hy,hs⟩ := unnormalize hp hd hx hrem
  have ha (k : K) : (x,y k) ∈ mates C :=
    mate_of_range hp hx (hy k) (CutLever.atom_mem (remMat C x) w y hw hs k)
  have ho := mate_sum hp hx w y hw hs ha
  obtain ⟨i,j,hi,hj⟩ := opposite (w := fun k => w k / weight C (y k))
      (g := fun k => value C (x,y k))
      (fun k => div_pos (hw k) (weight_pos hp (hy k))) ho
  exact ⟨_,ha i,_,ha j,hi,hj⟩

/-- An orientation zero exists on the whole inverse-orthogonal pair space.
The two witnesses for opposite signs may lie on disconnected fibers. -/
theorem orientation_zero {C : Out} (hp : C.PosDef) (hc : C ∈ cut) :
    ∃ p ∈ mates C, value C p = 0 := by
  have hd := ((cut_iff _).mp hc).2.1
  obtain ⟨p,hp',q,hq,hl,hr⟩ := mates_opposite hp hd (maximal hc hp)
  exact (mates_connected hp hd).isPreconnected.intermediate_value hp' hq
    (value_cont hp) (show (0:ℝ) ∈ Set.Icc (value C p) (value C q) from ⟨hl,hr⟩)

def FourTerms (C : Out) := ∃ (w : Fin 4 → ℝ) (u : Fin 4 → Vec),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, UnitPhase (u k)) ∧
    C = ∑ k, w k • atom (u k)

theorem four_of_zero {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    {p : Vec × Vec} (hm : p ∈ mates C) (hz : value C p = 0) : FourTerms C := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,ho⟩ := hm
  let r := weight C x
  let s := weight C y
  let G := C - r • atom x - s • atom y
  have hR : G.PosSemidef ∧ G.rank = C.rank - 2 :=
    CutLever.sub_pair C x y hp (phase_nonzero hx) (phase_nonzero hy) ho
  have hg : G.rank = 2 := by rw [hR.2,rank_four hp]
  have hdiag (i : Fin 4) : G i i = ((1-r-s:ℝ):ℂ) := by
    simp only [G,Matrix.sub_apply,Matrix.smul_apply,hd,atom_unit hx,atom_unit hy,
      Complex.real_smul,mul_one,Complex.ofReal_sub,Complex.ofReal_one]
  obtain ⟨a,b,u,v,ha,hb,hs,hu,hv,he⟩ := CutPauli.positive_two_phase hR.1 hg hdiag hz
  refine ⟨![r,s,a,b],![x,y,u,v],?_,?_,?_,?_⟩
  · intro k
    fin_cases k
    · exact (weight_pos hp hx).le
    · exact (weight_pos hp hy).le
    · exact ha.le
    · exact hb.le
  · rw [Fin.sum_univ_four]
    change r+s+a+b=1
    linarith only [hs]
  · intro k
    fin_cases k
    · exact hx
    · exact hy
    · exact hu
    · exact hv
  · rw [Fin.sum_univ_four]
    change C = r • atom x + s • atom y + a • atom u + b • atom v
    rw [add_assoc,← show G = a • atom u + b • atom v from he]
    unfold G
    abel

theorem positive_four {C : Out} (hp : C.PosDef) (hc : C ∈ cut) : FourTerms C := by
  obtain ⟨p,hm,hz⟩ := orientation_zero hp hc
  exact four_of_zero hp ((cut_iff _).mp hc).2.1 hm hz

end CutTorus
