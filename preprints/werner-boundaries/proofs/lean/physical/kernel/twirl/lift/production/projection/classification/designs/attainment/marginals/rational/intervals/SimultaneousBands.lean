import ThresholdBands

/-! # Every list on every open interval simultaneously -/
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


variable {L : Set (Setoid ι)} {r j : ℕ} {C t z : ℝ} {Z : Operator ι β}
  {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J}
  {c : Circuits ι r C}

theorem cutoff (hL : L.Nonempty) (hj : r ≤ j) (hn : j < Fintype.card ι) :
    excess r L ≤ j-r ↔ j+1 = Fintype.card ι ∨ Allowed j L := by
  by_cases he : j+1 = Fintype.card ι
  · have h := effective_cap hL
    rw [excess]
    exact iff_of_true (by omega) (Or.inl he)
  rw [or_iff_right he,effective_iff hL (by omega),excess,excess]
  omega

def Ordered (n r : ℕ) (t : ℝ) : Prop :=
  ∀ j k : ℕ, r ≤ j → j < k → k < n → 2 * gate (j-r) t < gate (k-r) t

theorem ordered_eventually (n r : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), Ordered n r t := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j k : Fin n, r ≤ j.val → j.val < k.val →
      2 * gate (j.val-r) t < gate (k.val-r) t := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases h : r ≤ j.val ∧ j.val < k.val
    · filter_upwards [gate_order (show j.val-r < k.val-r by omega)] with _ ht
      exact fun _ _ => ht
    exact Eventually.of_forall fun _ h1 h2 => False.elim (h ⟨h1,h2⟩)
  filter_upwards [h] with t ht
  exact fun j k hj hjk hk => ht ⟨j,hjk.trans hk⟩ ⟨k,hk⟩ hj hjk

theorem all_bands (h : CompleteLaw c w Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin (Fintype.card ι),
      (0 < gate (j.val-r) t ∧ gate (j.val-r) t < 2 * gate (j.val-r) t ∧
        2 * gate (j.val-r) t < 1) ∧
      ∀ L : Set (Setoid ι), L.Nonempty → ∀ z ∈ band (j.val-r) t,
        Correct r (j.val-r) L (mix (line Z w t) (white ι β) z) := by
  let : Finite (Setoid ι) := Finite.of_injective (@Setoid.r ι)
    (fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (line Z w t).trace = 1 :=
    h.optimum.boundary.exact.mono (fun _ he => he.2.1)
  apply eventually_all.mpr
  intro j
  apply (gate_range _).and
  apply eventually_all.mpr
  intro L
  by_cases hL : L.Nonempty
  · filter_upwards [band_correct hL (h.optimum.sharp L hL) ht (j.val-r)] with t ht
    exact fun _ => ht
  exact Eventually.of_forall fun _ hn => False.elim (hL hn)

structure Status (j : ℕ) (X : Operator ι β) : Prop where
  state : X.PosDef ∧ X.trace = 1 ∧ Werner X
  strict : ∀ S : Finset ι, (pt S X).PosDef
  proper : ∀ S : Finset ι, S ≠ univ →
    ∀ L : Set (Setoid ↥S), L.Nonempty → Robust (marginal S X) L
  tests : ∀ L : Set (Setoid ι), L.Nonempty →
    (X ∈ separable β L ↔ j+1 = Fintype.card ι ∨ Allowed j L) ∧
      (X ∈ separable β L → Robust X L)

theorem status_of_regular {δ : ℝ} (h : Regular X δ)
    (hx : X.PosSemidef) (ht : X.trace = 1) (hw : Werner X)
    (hj : r ≤ j) (hn : j < Fintype.card ι) (hz : 0 < z) (hz' : z < 1)
    (hc : ∀ L : Set (Setoid ι), L.Nonempty → Correct r (j-r) L (mix X (white ι β) z)) :
    Status j (mix X (white ι β) z) := by
  refine ⟨⟨noisy_definite hz hz' hx,mix_trace ht (white_trace _ _) z,
    werner_add (werner_smul _ hw) (werner_smul _ white_werner)⟩,?_,?_,?_⟩
  · intro S
    rw [mix,map_add,map_smul,map_smul,pt_white]
    exact noisy_definite hz hz' (h.ppt S)
  · intro S hs L hL
    rw [marginal_mix]
    obtain ⟨ht,_,hm⟩ := h.proper S hs
    exact robust_hull hL (mix_trace ht (white_trace _ _) z)
      (mul_pos hz whiteRad_pos) (fun _ => mix_ball hz hz' hL (hm L hL))
  intro L hL
  obtain ⟨hl,hi⟩ := hc L hL
  exact ⟨hl.trans (cutoff hL hj hn),fun h => hi (hl.mp h)⟩

end WBBoundary.Intervals
