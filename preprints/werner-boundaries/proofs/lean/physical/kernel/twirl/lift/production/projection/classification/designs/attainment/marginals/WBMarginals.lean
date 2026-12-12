import ProperMarginals
import Cuts

/-! # Simultaneous proper marginals and all partial transposes -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Marginals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}


open Filter Topology
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  {w : ι → J} {r : ℕ} {C : ℝ} {c : Circuits ι r C}

structure Regular (X : Operator ι β) (z : ℝ) : Prop where
  ppt : ∀ S : Finset ι, (pt S X).PosSemidef
  strict : ∀ S : Finset ι, (pt S (mix X (white ι β) z)).PosDef
  proper : ∀ S : Finset ι, S ≠ univ →
    (marginal S X).trace = 1 ∧ Werner (marginal S X) ∧
    ∀ L : Set (Setoid ↥S), L.Nonempty → marginal S X ∈ tested β L
  interior : ∀ S : Finset ι, S ≠ univ →
    let T := marginal S (mix X (white ι β) z)
    0 < z * whiteRad ↥S β ∧ T.trace = 1 ∧ Werner T ∧ T.PosDef ∧
    ∀ L : Set (Setoid ↥S), L.Nonempty → ∀ B : Operator ↥S β,
      B.IsHermitian → ‖B‖ ≤ z * whiteRad ↥S β → T+B ∈ tested β L

structure CompleteLaw (c : Circuits ι r C) (w : ι → J) (Z : Operator ι β) : Prop where
  optimum : AttainedLaw c w Z
  regular : ∀ᶠ t in 𝓝[>] (0:ℝ), Regular (line Z w t) (fraction ι r C (target w t))

theorem complete (ha : Aᴴ * A = 1) (hm : Fintype.card α + 2 = Fintype.card ι)
    (hd : Fintype.card ι - 1 ≤ Fintype.card β) (h : BoundaryLaw c w (base ι A)) :
    CompleteLaw c w (base ι A) := by
  refine ⟨attained_law hd h,?_⟩
  have hc := c.order
  have hr := h.design.room
  filter_upwards [marginal_line ha hm hd h.design.center,h.exact,h.profile] with t hL hex hp
  have H (S : Finset ι) := (hex.2.2.2.2 _).mpr (cut_allowed hc (by omega) S)
  obtain ⟨hz,hz'⟩ := hp.noise
  refine ⟨fun S => pt_positive S (H S),fun S => pt_definite S hz hz' (H S),?_,?_⟩
  · intro S hs
    exact ⟨(marginal_trace S _).trans hex.2.1,marginal_werner _ hex.2.2.1,hL S hs⟩
  intro S hs
  refine ⟨mul_pos hz whiteRad_pos,(marginal_trace S _).trans hp.trace,
    marginal_werner S hp.invariant,?_,?_⟩
  · rw [marginal_mix]
    exact noisy_definite hz hz' (tested_positive (hL S hs _ (Set.singleton_nonempty ⊥)))
  intro L hB B hH hb
  rw [marginal_mix]
  exact mix_ball hz hz' hB (hL S hs L hB) hH hb

theorem all_sites (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d) :
    let F := concrete n r hr hn
    CompleteLaw F.circuits F.columns (reference n d (by omega) hd) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin (n-2)) := ⟨⟨0,by omega⟩⟩
  exact complete (embedding_isometry (firstSlots n d hd)) (by simp;omega)
    (by simp;omega) (all_n n d r hr hn hd)

end WBBoundary.Marginals
#print axioms WBBoundary.Marginals.marginal_read
#print axioms WBBoundary.Marginals.marginal_werner
#print axioms WBBoundary.Marginals.marginal_anti
#print axioms WBBoundary.Marginals.proper_decomposition
#print axioms WBBoundary.Marginals.marginal_line
#print axioms WBBoundary.Marginals.pt_product
#print axioms WBBoundary.Marginals.pt_positive
#print axioms WBBoundary.Marginals.pt_definite
#print axioms WBBoundary.Marginals.all_sites
