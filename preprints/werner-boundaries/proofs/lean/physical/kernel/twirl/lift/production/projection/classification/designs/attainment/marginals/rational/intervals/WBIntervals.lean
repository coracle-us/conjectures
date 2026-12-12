import SimultaneousBands

/-! # All successive list rules along one rationally specified white-noise line -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
open WBBoundary.Rational Filter Topology
namespace WBBoundary.Intervals
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

variable {r : ℕ} {C t z : ℝ} {Z : Operator ι β}
  {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J}
  {c : Circuits ι r C}

structure Successive (r : ℕ) (t : ℝ) (X : Operator ι β) : Prop where
  positive : 0 < t ∧ X.PosSemidef ∧ X.trace = 1 ∧ Werner X
  ordered : Ordered (Fintype.card ι) r t
  rules : ∀ j : ℕ, r ≤ j → j < Fintype.card ι →
    let k := j-r
    (0 < gate k t ∧ gate k t < 2 * gate k t ∧ 2 * gate k t < 1) ∧
    (∀ z ∈ band k t, Status j (mix X (white ι β) z)) ∧
    ∃ q : ℚ, (q : ℝ) ∈ band k t

theorem successive (h : CompleteLaw c w Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Successive r t (line Z w t) := by
  filter_upwards [h.optimum.boundary.exact,h.regular,ordered_eventually (Fintype.card ι) r,
    all_bands h,self_mem_nhdsWithin] with t hx hr ho hb ht
  refine ⟨⟨ht,hx.1,hx.2.1,hx.2.2.1⟩,ho,?_⟩
  intro j hj hn
  obtain ⟨hs,hc⟩ := hb ⟨j,hn⟩
  refine ⟨hs,?_,?_⟩
  · intro z hz
    exact status_of_regular hr hx.1 hx.2.1 hx.2.2.1 hj hn (hs.1.trans hz.1)
      (hz.2.trans hs.2.2) (fun _ hL => hc _ hL _ hz)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs.2.1
  exact ⟨q,hq,hq'⟩

omit [Nonempty β] in
theorem mix_rational (h : Entries X) (q : ℚ) : Entries (mix X (white ι β) (q : ℝ)) := by
  rw [mix]
  refine Entries.add (Entries.smul ?_ h) (Entries.smul ?_ Entries.uniform)
  · push_cast
    exact Q.one.sub (Q.rat _)
  rw [Complex.ofReal_ratCast]
  exact Q.rat _

omit [Nonempty β] in
theorem Successive.rational (hs : Successive r t X) (hx : Entries X)
    (j : ℕ) (hj : r ≤ j) (hn : j < Fintype.card ι) :
    ∃ q : ℚ, (q : ℝ) ∈ band (j-r) t ∧ Entries (mix X (white ι β) (q : ℝ)) ∧
      Status j (mix X (white ι β) (q : ℝ)) := by
  obtain ⟨_,h,q,hq⟩ := hs.rules j hj hn
  exact ⟨q,hq,mix_rational hx q,h _ hq⟩

theorem all_rules (n d r : ℕ) (hr : 1 ≤ r) (hn : r+1 < n) (hd : n-1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    let F := concrete n r hr hn
    let Z := reference n d (by omega) hd
    ∃ t : ℚ, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧
      Entries (line Z F.columns t) ∧ Successive r t (line Z F.columns t) ∧
      Certificate r (noisy F.circuits Z F.columns t)
        (witness (Fin d) F.circuits (target F.columns t)) := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin (n-2)) := ⟨⟨0,by omega⟩⟩
  let F := concrete n r hr hn
  let A := embedding (firstSlots n d hd)
  have ha : Aᴴ * A = 1 := embedding_isometry _
  have hm : Fintype.card (Fin (n-2)) + 2 = Fintype.card (Fin n) := by simp; omega
  have hβ : Fintype.card (Fin n) - 1 ≤ Fintype.card (Fin d) := by simp; omega
  let Z := base (Fin n) A
  refine choose_step (p:=fun t => Entries (line Z F.columns t) ∧
    Successive r t (line Z F.columns t) ∧
      Certificate r (noisy F.circuits Z F.columns t)
        (witness (Fin d) F.circuits (target F.columns t))) ?_ hε
  filter_upwards [successive (all_sites n d r hr hn hd),rational_path F ha hm hβ] with t hs hp
  exact fun h => ⟨line_rational F ha hβ h,hs,hp h⟩

end WBBoundary.Intervals
#print axioms WBBoundary.Intervals.band_correct
#print axioms WBBoundary.Intervals.ordered_eventually
#print axioms WBBoundary.Intervals.all_bands
#print axioms WBBoundary.Intervals.successive
#print axioms WBBoundary.Intervals.Successive.rational
#print axioms WBBoundary.Intervals.all_rules
