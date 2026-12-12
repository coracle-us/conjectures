import OrdersAttained

/-! # Attained optimal trace, white-noise and trace-distance bounds -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  {w : ι → J} {Z : Operator ι β} {r : ℕ} {C : ℝ} {c : Circuits ι r C}

structure AttainedLaw (c : Circuits ι r C) (w : ι → J) (Z : Operator ι β) : Prop where
  boundary : BoundaryLaw c w Z
  mass : ∀ L : Set (Setoid ι), L.Nonempty →
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      ∃ X ∈ tested β L, Werner X ∧ Y X = correctedGram w ε ∧
        (∀ T ∈ tested β L, Y T = correctedGram w ε → X.trace.re ≤ T.trace.re) ∧
        l ≤ X.trace.re * ε ^ excess r L ∧ X.trace.re * ε ^ excess r L ≤ h
  sharp : ∀ L : Set (Setoid ι), L.Nonempty → SharpMinimum (tested β L) Z w (excess r L)
  intersection : ∀ {η : Type} [Fintype η] (L : η → Set (Setoid ι)), (∀ i, (L i).Nonempty) →
    ∀ i, (∀ j, excess r (L j) ≤ excess r (L i)) →
      SharpMinimum (⨅ j, tested β (L j)) Z w (excess r (L i))

theorem attained_law (hd : Fintype.card ι - 1 ≤ Fintype.card β)
    (h : BoundaryLaw c w Z) : AttainedLaw c w Z := by
  have hn := h.design.room
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨_,ht,_,hz⟩ := h.reference
  refine ⟨h,fun L hL => attained q (h.mass L hL),fun L hL =>
    sharp_minimum h.design hd ht hz (compact_slice q L) (white_mem hL) (h.sharp L hL),?_⟩
  intro η inst L hL i hi
  exact sharp_minimum h.design hd ht hz (intersection_compact i q L)
    ((Submodule.mem_iInf _).mpr (fun j => white_mem (hL j))) (h.intersection L hL i hi)

theorem all_orders (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d) :
    let F := concrete n r hr hn
    AttainedLaw F.circuits F.columns (reference n d (by omega) hd) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  exact attained_law (by rw [Fintype.card_fin,Fintype.card_fin]; exact hd)
    (all_n n d r hr hn hd)

end WBBoundary.Attainment
#print axioms WBBoundary.Attainment.closed_products
#print axioms WBBoundary.Attainment.compact_slice
#print axioms WBBoundary.Attainment.compact_bounded
#print axioms WBBoundary.Attainment.minimum_mass
#print axioms WBBoundary.Attainment.optimal_exists
#print axioms WBBoundary.Attainment.traceNorm_lower
#print axioms WBBoundary.Attainment.traceNorm_upper
#print axioms WBBoundary.Attainment.sharp_minimum
#print axioms WBBoundary.Attainment.all_orders
