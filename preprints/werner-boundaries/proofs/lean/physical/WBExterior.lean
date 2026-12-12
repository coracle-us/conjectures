import PowerConsequences

/-! # The physical witness on the normalized signal line -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace WBBoundary.Physical
variable {α β J : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] {r : ℕ} {C t : ℝ}
  {Z : Operator α β} {v : α → J}

def target (v : α → J) (t : ℝ) := t * signal v / (1+t*massSlope v)

def noisy (_c : Circuits α r C) (Z : Operator α β) (v : α → J) (t : ℝ) :=
  mix (line Z v t) (white α β) (fraction α r C (target v t))

theorem line_values (c : Circuits α r C) (q : α) (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hZ : Z.trace = 1) (hz : Y Z = 0) (ht : 0 < t) :
    0 < target v t ∧ (line Z v t).trace = 1 ∧
      (observables β c).R (line Z v t) = target v t ∧ (observables β c).K (line Z v t) = 0 := by
  have p := section_path c hd q hZ hz hv hs hc
  have hμ := p.nonneg
  have h : 0 < 1+t*massSlope v := by positivity
  refine ⟨div_pos (mul_pos ht hs) h,?_,?_,?_⟩
  · rw [line,ray,trace_smul,trace_add,trace_smul,hZ,section_trace hd hv,
      Complex.real_smul,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_one,
      ← Complex.ofReal_add,← Complex.ofReal_mul,inv_mul_cancel₀ h.ne']
  · rw [line,ray,map_smul,map_add,map_smul,p.base_null,p.direction_signal,zero_add,
      smul_eq_mul,smul_eq_mul,target,inv_mul_eq_div]
  rw [line,ray,map_smul,map_add,map_smul,p.base_defect,p.direction_defect,smul_zero,
    add_zero,smul_zero]

theorem common_witness (c : Circuits α r C) (hn : r+1 < Fintype.card α)
    (hd : Fintype.card α - 1 ≤ Fintype.card β)
    (hv : ∑ i, v i = 0) (hs : 0 < signal v)
    (hc : ∀ U : Finset α, U.card = r+1 → ∑ i ∈ U, c.coeff U i • v i = 0)
    (hZ : Z.trace = 1) (hz : Y Z = 0) (ht : 0 < t) :
    let s := target v t
    let d := fraction α r C s
    let W := witness β c s
    let X := noisy c Z v t
    0 < s ∧ 0 < d ∧ d < 1 ∧ W.IsHermitian ∧ Werner W ∧
      X.trace = 1 ∧ (trace (X * W)).re ≤ -d*s^2 ∧
      ∀ L, AtLeast (r+1) L → X ∉ tested β L ∧
        ∀ T ∈ tested β L, 0 ≤ (trace (T * W)).re := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨hs',ht',hr,hk⟩ := line_values c q hd hv hs hc hZ hz ht
  obtain ⟨hd0,hd1,hmargin⟩ := witness_margin c q hs' ht' hr hk
  refine ⟨hs',hd0,hd1,Wop_hermitian _ _ _,Wop_werner _ _ _,?_,hmargin,?_⟩
  · rw [noisy,mix,trace_add,trace_smul,trace_smul,white_trace,ht',
      Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  intro L hL
  refine ⟨?_,fun _ hT => witness_valid c hL hn _ hT⟩
  intro hX
  have h1 := witness_valid c hL hn (target v t) hX
  exact (h1.trans hmargin).not_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos hd0)
    (sq_pos_of_pos hs'))

end WBBoundary.Physical
#print axioms WBBoundary.Physical.gram
#print axioms WBBoundary.Physical.Y_positive
#print axioms WBBoundary.Physical.quadratic
#print axioms WBBoundary.Physical.power
#print axioms WBBoundary.Physical.robust
#print axioms WBBoundary.Physical.common_witness
#print axioms WBBoundary.Physical.mass_lower
#print axioms WBBoundary.Physical.distance_lower
#print axioms WBBoundary.Physical.noise_lower
