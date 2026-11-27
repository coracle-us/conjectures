import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Very Well-Covered Graphs: Core Definitions, Favaron Sufficiency, Master Formula, and Kronecker Engine

This module defines very well-covered (VWC) graphs, corona graphs, independence polynomials,
unimodality, log-concavity, and strict interior modes directly on Mathlib's `SimpleGraph`,
`SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.IsIsolated`, and `Polynomial ℕ`.

It also proves:
* Favaron's (1982) Sufficiency Theorem (`FavaronMatching.isVeryWellCovered`),
* The canonical `(D, H)` VWC constructor `vwcGraph` and its Master Formula (`indepPoly_vwcGraph`),
* Corona graph properties (`coronaGraph_vwc`, `coronaGraph_connected`, `indepPoly_coronaGraph`),
* Disjoint union and graph join polynomial identities,
* A verified pure-kernel Kronecker substitution & binary-tree unpacking engine for certifying
  exact global peak sets, dip sets, and log-concavity failure sets of large independence polynomials.
-/

namespace Conjectures.VWC

universe u

open SimpleGraph Polynomial

/-! ### Core Graph-Theoretic and Polynomial Definitions -/

/-- A finite simple graph `G` is *well-covered* if every maximal independent set
    has cardinality equal to `G.indepNum`. -/
def IsWellCovered {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, Maximal G.IsIndepSet (s : Set V) → s.card = G.indepNum

/-- A finite simple graph `G` is *very well-covered* (VWC) if it is well-covered,
    has no isolated vertices, and satisfies `|V| = 2 * α(G)`. -/
def IsVeryWellCovered {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsWellCovered G ∧ (∀ v : V, ¬ G.IsIsolated v) ∧ Fintype.card V = 2 * G.indepNum

/-- The corona graph `H ∘ K₁` on vertex type `U × Bool`, where `(u, false)` are the
    skeleton vertices (carrying `H`) and `(u, true)` are pendant leaves attached to `(u, false)`. -/
def coronaGraph {U : Type*} (H : SimpleGraph U) : SimpleGraph (U × Bool) where
  Adj v w :=
    match v, w with
    | (u₁, false), (u₂, false) => H.Adj u₁ u₂
    | (u₁, false), (u₂, true) => u₁ = u₂
    | (u₁, true), (u₂, false) => u₁ = u₂
    | (_, true), (_, true) => False
  symm := ⟨by
    rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp_all [SimpleGraph.Adj.symm]⟩
  loopless := ⟨by
    rintro ⟨u, b⟩
    cases b
    · exact H.loopless.irrefl u
    · exact id⟩

/-- `G` is a corona graph `H ∘ K₁` if it is isomorphic to `coronaGraph H` for some simple graph `H`. -/
def IsCoronaGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (U : Type u) (H : SimpleGraph U), Nonempty (G ≃g coronaGraph H)

/-- The independence polynomial `I(G; x) = ∑_{S indep} x^|S| ∈ ℕ[X]` of a finite simple graph `G`,
    defined directly from Mathlib's `SimpleGraph.IsIndepSet`. -/
noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℕ :=
  letI := Classical.decEq V
  letI := Classical.decRel G.Adj
  ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V)),
    (Polynomial.X : Polynomial ℕ) ^ s.card

/-- A nonnegative integer polynomial is *unimodal* if its coefficient sequence rises weakly
    to some peak index and then falls weakly thereafter. -/
def IsUnimodal (p : Polynomial ℕ) : Prop :=
  ∃ peak : ℕ,
    (∀ i j : ℕ, i ≤ j → j ≤ peak → p.coeff i ≤ p.coeff j) ∧
    (∀ i j : ℕ, peak ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)

/-- A nonnegative integer polynomial is *log-concave* if `s_k^2 ≥ s_{k-1} * s_{k+1}`
    for all `k ≥ 1`. -/
def IsLogConcave (p : Polynomial ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → p.coeff (k - 1) * p.coeff (k + 1) ≤ (p.coeff k) ^ 2

/-- `k` is a *strict interior local maximum* of `p`. -/
def StrictPeakAt (p : Polynomial ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < p.natDegree ∧ p.coeff (k - 1) < p.coeff k ∧ p.coeff (k + 1) < p.coeff k

/-- `k` is a *strict interior local minimum* (dip) of `p`. -/
def StrictDipAt (p : Polynomial ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < p.natDegree ∧ p.coeff k < p.coeff (k - 1) ∧ p.coeff k < p.coeff (k + 1)

/-- `p` has at least `L` strict interior local maxima separated by `L - 1` strict interior
    local minima (`peak_0 < dip_0 < peak_1 < ... < peak_{L-1}`). -/
def HasAtLeastLStrictModes (p : Polynomial ℕ) (L : ℕ) : Prop :=
  ∃ (peaks : Fin L → ℕ) (dips : Fin (L - 1) → ℕ),
    (∀ i : Fin L, StrictPeakAt p (peaks i)) ∧
    (∀ i : Fin (L - 1), StrictDipAt p (dips i)) ∧
    (∀ i : Fin (L - 1),
      peaks ⟨i.val, by omega⟩ < dips i ∧ dips i < peaks ⟨i.val + 1, by omega⟩)

/-! ### Basic Properties of `indepPoly`, `IsUnimodal`, and `IsLogConcave` -/

theorem not_isLogConcave_of_witness {p : Polynomial ℕ} {k : ℕ}
    (hk : 1 ≤ k) (h : (p.coeff k) ^ 2 < p.coeff (k - 1) * p.coeff (k + 1)) :
    ¬ IsLogConcave p := by
  intro hlc
  exact Nat.not_le_of_lt h (hlc k hk)

theorem not_isUnimodal_of_dip {p : Polynomial ℕ} {k : ℕ}
    (_hk : 1 ≤ k) (hL : p.coeff k < p.coeff (k - 1)) (hR : p.coeff k < p.coeff (k + 1)) :
    ¬ IsUnimodal p := by
  rintro ⟨peak, hinc, hdec⟩
  by_cases hle : k ≤ peak
  · have := hinc (k - 1) k (Nat.sub_le k 1) hle
    omega
  · have hpk : peak ≤ k := by omega
    have := hdec k (k + 1) hpk (Nat.le_succ k)
    omega

theorem not_isUnimodal_of_strictDip {p : Polynomial ℕ} {k : ℕ} (h : StrictDipAt p k) :
    ¬ IsUnimodal p :=
  not_isUnimodal_of_dip h.1 h.2.2.1 h.2.2.2

theorem coeff_indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    (indepPoly G).coeff k =
      (Finset.univ.powerset.filter (fun s : Finset V => G.IsNIndepSet k s)).card := by
  classical
  unfold indepPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    G.isNIndepSet_iff]
  constructor
  · rintro ⟨hi, hk⟩
    exact ⟨hi, hk.symm⟩
  · rintro ⟨hi, hk⟩
    exact ⟨hi, hk.symm⟩

theorem natDegree_indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).natDegree = G.indepNum := by
  classical
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_indepPoly, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    have hle : s.card ≤ G.indepNum := hs.isIndepSet.card_le_indepNum
    have hsc : s.card = N := hs.card_eq
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_indepPoly]
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hmem : s ∈ Finset.univ.powerset.filter (fun t : Finset V => G.IsNIndepSet G.indepNum t) := by
      simp [hs]
    exact Finset.card_ne_zero_of_mem hmem

theorem indepPoly_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    indepPoly G = indepPoly G' := by
  classical
  unfold indepPoly
  refine Finset.sum_bij (fun s _ => s.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs ⊢
    rw [SimpleGraph.isIndepSet_iff] at hs ⊢
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u ≠ v := fun h => hxy (congrArg e.toEquiv h)
    change ¬ G'.Adj (e u) (e v)
    rw [e.map_rel_iff]
    exact hs hu hv huv
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at ht
    refine ⟨t.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [SimpleGraph.isIndepSet_iff] at ht ⊢
      intro u hu v hv huv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      have hxy : x ≠ y := fun h => huv (congrArg e.symm.toEquiv h)
      change ¬ G.Adj (e.symm x) (e.symm y)
      rw [e.symm.map_rel_iff]
      exact ht hx hy hxy
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
  · intro s _
    simp

/-- Helper: `∑ R ∈ A.powerset, X^|R| = (1 + X)^|A|`. -/
theorem sum_powerset_X_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ R ∈ A.powerset, (Polynomial.X : Polynomial ℕ) ^ R.card = (1 + Polynomial.X) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro t₁ ht₁ t₂ ht₂ h
        have h1 : a ∉ t₁ := fun hmem => ha (Finset.mem_powerset.mp ht₁ hmem)
        have h2 : a ∉ t₂ := fun hmem => ha (Finset.mem_powerset.mp ht₂ hmem)
        ext x
        by_cases hx : x = a
        · subst hx; simp [h1, h2]
        · have := Finset.ext_iff.mp h x
          simpa [Finset.mem_insert, hx] using this)]
      have hcard : ∀ t ∈ s.powerset,
          (Polynomial.X : Polynomial ℕ) ^ (insert a t).card =
            Polynomial.X * (Polynomial.X : Polynomial ℕ) ^ t.card := by
        intro t ht
        have hat : a ∉ t := fun hmem => ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hat, pow_succ']
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, ih, Finset.card_insert_of_notMem ha,
        pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_image] at ht₂
      obtain ⟨u, _, rfl⟩ := ht₂
      exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

/-! ### Favaron's (1982) Sufficiency Theorem -/

/-- A Favaron matching on `G` is a fixed-point-free involution `mate` whose edges form a
    perfect matching satisfying Favaron's properties (P1) and (P2). -/
structure FavaronMatching {V : Type*} (G : SimpleGraph V) where
  mate : V → V
  mate_invol : ∀ v, mate (mate v) = v
  mate_adj : ∀ v, G.Adj v (mate v)
  p1 : ∀ v w, ¬ (G.Adj v w ∧ G.Adj (mate v) w)
  p2 : ∀ v u w, G.Adj v u → u ≠ mate v → G.Adj (mate v) w → w ≠ v → G.Adj u w

theorem FavaronMatching.mate_ne {V : Type*} {G : SimpleGraph V}
    (M : FavaronMatching G) (v : V) : M.mate v ≠ v :=
  (G.ne_of_adj (M.mate_adj v)).symm

theorem FavaronMatching.mate_injective {V : Type*} {G : SimpleGraph V}
    (M : FavaronMatching G) : Function.Injective M.mate :=
  Function.LeftInverse.injective M.mate_invol

theorem FavaronMatching.not_isIsolated {V : Type*} {G : SimpleGraph V}
    (M : FavaronMatching G) (v : V) : ¬ G.IsIsolated v :=
  G.exists_adj_iff_not_isIsolated.mp ⟨M.mate v, M.mate_adj v⟩

/-- Every independent set meets each matched pair `{v, mate v}` in at most one vertex. -/
theorem FavaronMatching.indep_not_both {V : Type*} {G : SimpleGraph V}
    (M : FavaronMatching G) {s : Set V} (hs : G.IsIndepSet s) {v : V} (hv : v ∈ s) :
    M.mate v ∉ s := fun hm =>
  hs hv hm (M.mate_ne v).symm (M.mate_adj v)

/-- Favaron's key lemma: every maximal independent set meets every matched pair `{v, mate v}`. -/
theorem FavaronMatching.maximal_hits_pair {V : Type*} {G : SimpleGraph V}
    (M : FavaronMatching G) {s : Set V} (hs : Maximal G.IsIndepSet s) (v : V) :
    v ∈ s ∨ M.mate v ∈ s := by
  by_contra h
  push Not at h
  obtain ⟨hv, hmv⟩ := h
  have h1 : ∃ u ∈ s, G.Adj v u := by
    by_contra hall
    push Not at hall
    have hind : G.IsIndepSet (insert v s) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hall b hb'
      · exact fun hadj => hall a ha' hadj.symm
      · exact hs.prop ha' hb' hab
    have hsub : insert v s ⊆ s := hs.le_of_ge hind (Set.subset_insert v s)
    exact hv (hsub (Set.mem_insert v s))
  have h2 : ∃ w ∈ s, G.Adj (M.mate v) w := by
    by_contra hall
    push Not at hall
    have hind : G.IsIndepSet (insert (M.mate v) s) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hall b hb'
      · exact fun hadj => hall a ha' hadj.symm
      · exact hs.prop ha' hb' hab
    have hsub : insert (M.mate v) s ⊆ s := hs.le_of_ge hind (Set.subset_insert (M.mate v) s)
    exact hmv (hsub (Set.mem_insert (M.mate v) s))
  obtain ⟨u, hu, hvu⟩ := h1
  obtain ⟨w, hw, hmvw⟩ := h2
  have hu_ne : u ≠ M.mate v := fun heq => hmv (heq ▸ hu)
  have hw_ne : w ≠ v := fun heq => hv (heq ▸ hw)
  have huw_ne : u ≠ w := fun heq => M.p1 v u ⟨hvu, heq ▸ hmvw⟩
  have hadj : G.Adj u w := M.p2 v u w hvu hu_ne hmvw hw_ne
  exact hs.prop hu hw huw_ne hadj

theorem FavaronMatching.maximal_card_mul_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : FavaronMatching G) {s : Finset V} (hs : Maximal G.IsIndepSet (s : Set V)) :
    2 * s.card = Fintype.card V := by
  classical
  have hdisj : Disjoint s (s.image M.mate) := by
    rw [Finset.disjoint_left]
    intro v hv hvm
    rw [Finset.mem_image] at hvm
    obtain ⟨u, hu, rfl⟩ := hvm
    exact M.indep_not_both hs.prop hu hv
  have hunion : s ∪ s.image M.mate = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases M.maximal_hits_pair hs v with hv | hmv
    · exact Or.inl hv
    · exact Or.inr ⟨M.mate v, hmv, M.mate_invol v⟩
  have hcard : (s ∪ s.image M.mate).card = s.card + (s.image M.mate).card :=
    Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Finset.card_image_of_injective _ M.mate_injective] at hcard
  omega

/-- Every maximum independent set of a finite graph is maximal. -/
theorem isNIndepSet_indepNum_maximal {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsNIndepSet G.indepNum s) :
    Maximal G.IsIndepSet (s : Set V) := by
  classical
  refine ⟨hs.isIndepSet, ?_⟩
  intro t ht hst
  set tf : Finset V := (Set.toFinite t).toFinset
  have htf : (tf : Set V) = t := Set.Finite.coe_toFinset (Set.toFinite t)
  have hle : tf.card ≤ G.indepNum :=
    SimpleGraph.IsIndepSet.card_le_indepNum (htf.symm ▸ ht)
  have hsc : s.card = G.indepNum := hs.card_eq
  have hsub : s ⊆ tf := fun x hx => (Set.Finite.mem_toFinset (Set.toFinite t)).mpr (hst hx)
  have heq : s = tf := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x hx
  have hx' : x ∈ tf := (Set.Finite.mem_toFinset (Set.toFinite t)).mpr hx
  rw [← heq] at hx'
  exact hx'

/-- Favaron's (1982) Sufficiency Theorem: any finite simple graph admitting a `FavaronMatching`
    is very well-covered (`IsVeryWellCovered G`), with `|V| = 2 * G.indepNum`. -/
theorem FavaronMatching.isVeryWellCovered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : FavaronMatching G) : IsVeryWellCovered G := by
  obtain ⟨s₀, hs₀⟩ := G.exists_isNIndepSet_indepNum
  have hmax₀ : Maximal G.IsIndepSet (s₀ : Set V) := isNIndepSet_indepNum_maximal hs₀
  have hcard₀ : 2 * G.indepNum = Fintype.card V := by
    rw [← hs₀.card_eq]
    exact M.maximal_card_mul_two hmax₀
  refine ⟨?_, M.not_isIsolated, hcard₀.symm⟩
  intro s hs
  have hcs := M.maximal_card_mul_two hs
  omega

theorem FavaronMatching.indepNum_mul_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : FavaronMatching G) : 2 * G.indepNum = Fintype.card V :=
  M.isVeryWellCovered.2.2.symm

/-! ### Canonical `(D, H)` VWC Graph Construction and Master Formula -/

/-- Canonical VWC graph `G(D, H)` on `U × Bool`, where `(u, false)` is `x_u` and `(u, true)` is `y_u`.
    Requires `D` to be a preorder (reflexive and transitive) satisfying axioms (A) and (B). -/
def vwcGraph {U : Type*} (D : U → U → Prop) (H : SimpleGraph U) : SimpleGraph (U × Bool) where
  Adj v w :=
    match v, w with
    | (u₁, false), (u₂, false) => H.Adj u₁ u₂
    | (u₁, false), (u₂, true) => D u₂ u₁
    | (u₁, true), (u₂, false) => D u₁ u₂
    | (_, true), (_, true) => False
  symm := ⟨by
    rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp_all [SimpleGraph.Adj.symm]⟩
  loopless := ⟨by
    rintro ⟨u, b⟩
    cases b
    · exact H.loopless.irrefl u
    · exact id⟩

/-- `vwcGraph D H` admits a Favaron matching whenever `D` is a preorder satisfying (A) and (B). -/
def vwcGraph_favaron {U : Type*} (D : U → U → Prop) (H : SimpleGraph U)
    (hrefl : ∀ u, D u u)
    (htrans : ∀ a b c, D a b → D b c → D a c)
    (hA : ∀ i j, D i j → ¬ H.Adj i j)
    (hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j) :
    FavaronMatching (vwcGraph D H) where
  mate v := (v.1, !v.2)
  mate_invol := by rintro ⟨u, b⟩; cases b <;> rfl
  mate_adj := by rintro ⟨u, b⟩; cases b <;> exact hrefl u
  p1 := by
    rintro ⟨u, b⟩ ⟨v, bw⟩ ⟨h1, h2⟩
    cases b <;> cases bw
    · exact hA u v h2 h1
    · exact h2
    · exact hA u v h1 h2
    · exact h1
  p2 := by
    rintro ⟨u, b⟩ ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h1 hne1 h2 hne2
    cases b
    · -- v = (u, false), mate v = (u, true), so h2 : D u v₂ (and b₂ = false)
      cases b₂
      · cases b₁
        · exact hB v₁ u v₂ h1.symm h2
        · exact htrans v₁ u v₂ h1 h2
      · exact h2.elim
    · -- v = (u, true), mate v = (u, false), so h1 : D u v₁ (and b₁ = false)
      cases b₁
      · cases b₂
        · exact (hB v₂ u v₁ h2.symm h1).symm
        · exact htrans v₂ u v₁ h2 h1
      · exact h1.elim

theorem vwcGraph_vwc {U : Type*} [Fintype U] (D : U → U → Prop) (H : SimpleGraph U)
    (hrefl : ∀ u, D u u)
    (htrans : ∀ a b c, D a b → D b c → D a c)
    (hA : ∀ i j, D i j → ¬ H.Adj i j)
    (hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j) :
    IsVeryWellCovered (vwcGraph D H) :=
  (vwcGraph_favaron D H hrefl htrans hA hB).isVeryWellCovered

theorem vwcGraph_indepNum {U : Type*} [Fintype U] (D : U → U → Prop) (H : SimpleGraph U)
    (hrefl : ∀ u, D u u)
    (htrans : ∀ a b c, D a b → D b c → D a c)
    (hA : ∀ i j, D i j → ¬ H.Adj i j)
    (hB : ∀ k i j, H.Adj k i → D i j → H.Adj k j) :
    (vwcGraph D H).indepNum = Fintype.card U := by
  have h := (vwcGraph_favaron D H hrefl htrans hA hB).indepNum_mul_two
  rw [Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- The downward closure `D⁻[S] = {i ∈ U : ∃ j ∈ S, D i j}`. -/
noncomputable def downClosed {U : Type*} [Fintype U] (D : U → U → Prop) (S : Finset U) : Finset U :=
  letI := Classical.decPred (fun i : U => ∃ j ∈ S, D i j)
  Finset.univ.filter (fun i : U => ∃ j ∈ S, D i j)

/-- Master Formula (Lemma 2.3): for every `G = vwcGraph D H`,
    `I(G; x) = ∑_{S ∈ I(H)} x^|S| * (1 + x)^(|U| - |D⁻[S]|)`. -/
theorem indepPoly_vwcGraph {U : Type*} [Fintype U] [DecidableEq U]
    (D : U → U → Prop) (H : SimpleGraph U) [DecidableRel H.Adj] :
    indepPoly (vwcGraph D H) =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U)),
        (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) := by
  let indH : Finset (Finset U) :=
    Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U))
  let freeY : Finset U → Finset U := fun S => Finset.univ \ downClosed D S
  have hfree_card : ∀ S : Finset U, (freeY S).card = Fintype.card U - (downClosed D S).card := by
    intro S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hrhs :
      ∑ S ∈ indH, (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card U - (downClosed D S).card) =
      ∑ S ∈ indH, ∑ R ∈ (freeY S).powerset,
          (Polynomial.X : Polynomial ℕ) ^ (S.card + R.card) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hfree_card S, ← sum_powerset_X_pow_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [pow_add]
  rw [hrhs]
  have hsigma :
      ∑ S ∈ indH, ∑ R ∈ (freeY S).powerset, (Polynomial.X : Polynomial ℕ) ^ (S.card + R.card) =
      ∑ p ∈ indH.sigma (fun S => (freeY S).powerset),
        (Polynomial.X : Polynomial ℕ) ^ (p.1.card + p.2.card) := by
    rw [Finset.sum_sigma]
  rw [hsigma]
  unfold indepPoly
  let embF : U ↪ U × Bool := ⟨fun u => (u, false), fun _ _ h => (Prod.mk.inj h).1⟩
  let embT : U ↪ U × Bool := ⟨fun u => (u, true), fun _ _ h => (Prod.mk.inj h).1⟩
  refine Finset.sum_bij (fun T _ =>
    (⟨Finset.univ.filter (fun u => (u, false) ∈ T),
      Finset.univ.filter (fun u => (u, true) ∈ T)⟩ : Sigma (fun _ => Finset U))) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hT
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [SimpleGraph.isIndepSet_iff]
      intro u hu v hv huv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
      have hne : (u, false) ≠ (v, false) := fun h => huv (Prod.mk.inj h).1
      exact hT hu hv hne
    · rw [Finset.mem_powerset]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [freeY, Finset.mem_sdiff, Finset.mem_univ, true_and, downClosed, Finset.mem_filter,
        not_exists, not_and]
      intro j hj hD
      exact hT hi hj (by simp) hD
  · intro T₁ _ T₂ _ h
    have h1 : Finset.univ.filter (fun u => (u, false) ∈ T₁) =
              Finset.univ.filter (fun u => (u, false) ∈ T₂) := congrArg Sigma.fst h
    have h2 : Finset.univ.filter (fun u => (u, true) ∈ T₁) =
              Finset.univ.filter (fun u => (u, true) ∈ T₂) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    ext ⟨u, b⟩
    cases b
    · simpa using Finset.ext_iff.mp h1 u
    · simpa using Finset.ext_iff.mp h2 u
  · rintro ⟨S, R⟩ hSR
    rw [Finset.mem_sigma] at hSR
    obtain ⟨hS, hR⟩ := hSR
    simp only [indH, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    rw [Finset.mem_powerset] at hR
    refine ⟨S.map embF ∪ R.map embT, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [SimpleGraph.isIndepSet_iff]
      rintro ⟨u, bu⟩ hu ⟨v, bv⟩ hv huv
      simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image, Finset.mem_coe,
        embF, embT] at hu hv
      cases bu <;> cases bv
      · rcases hu with ⟨u', hu', h1⟩ | ⟨_, _, h1⟩
        · rcases hv with ⟨v', hv', h2⟩ | ⟨_, _, h2⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, _⟩ := Prod.mk.inj h2
            exact hS hu' hv' (fun h => huv (by rw [h]))
          · exact Bool.noConfusion (Prod.mk.inj h2).2
        · exact Bool.noConfusion (Prod.mk.inj h1).2
      · rcases hu with ⟨u', hu', h1⟩ | ⟨_, _, h1⟩
        · rcases hv with ⟨_, _, h2⟩ | ⟨v', hv', h2⟩
          · exact Bool.noConfusion (Prod.mk.inj h2).2
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, _⟩ := Prod.mk.inj h2
            have hvR := hR hv'
            simp only [freeY, Finset.mem_sdiff, Finset.mem_univ, true_and, downClosed,
              Finset.mem_filter, not_exists, not_and] at hvR
            exact hvR u' hu'
        · exact Bool.noConfusion (Prod.mk.inj h1).2
      · rcases hu with ⟨_, _, h1⟩ | ⟨u', hu', h1⟩
        · exact Bool.noConfusion (Prod.mk.inj h1).2
        · rcases hv with ⟨v', hv', h2⟩ | ⟨_, _, h2⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, _⟩ := Prod.mk.inj h2
            have huR := hR hu'
            simp only [freeY, Finset.mem_sdiff, Finset.mem_univ, true_and, downClosed,
              Finset.mem_filter, not_exists, not_and] at huR
            exact huR v' hv'
          · exact Bool.noConfusion (Prod.mk.inj h2).2
      · intro h; exact h
    · have heF : ∀ u, embF u = (u, false) := fun _ => rfl
      have heT : ∀ u, embT u = (u, true) := fun _ => rfl
      apply Sigma.ext
      · ext u
        simp [heF, heT]
      · apply heq_of_eq
        ext u
        simp [heF, heT]
  · intro T _
    have heF : ∀ u, embF u = (u, false) := fun _ => rfl
    have heT : ∀ u, embT u = (u, true) := fun _ => rfl
    congr 1
    have hdisj : Disjoint ((Finset.univ.filter (fun u => (u, false) ∈ T)).map embF)
                          ((Finset.univ.filter (fun u => (u, true) ∈ T)).map embT) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, heF, heT] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1
      obtain ⟨_, _, h2'⟩ := h2
      have hbf : false = b := (Prod.mk.inj h1').2
      have hbt : true = b := (Prod.mk.inj h2').2
      exact Bool.noConfusion (hbf.trans hbt.symm)
    have hunion :
        (Finset.univ.filter (fun u => (u, false) ∈ T)).map embF ∪
        (Finset.univ.filter (fun u => (u, true) ∈ T)).map embT = T := by
      ext ⟨u, b⟩
      cases b <;> simp [heF, heT]
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_map, Finset.card_map] at hc
    exact hc

/-! ### Corona Graph Properties -/

theorem coronaGraph_eq_vwcGraph {U : Type*} (H : SimpleGraph U) :
    coronaGraph H = vwcGraph (· = ·) H := by
  ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [coronaGraph, vwcGraph, eq_comm]

theorem coronaGraph_vwc {U : Type*} [Fintype U] (H : SimpleGraph U) :
    IsVeryWellCovered (coronaGraph H) := by
  rw [coronaGraph_eq_vwcGraph]
  exact vwcGraph_vwc (· = ·) H (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ h => h ▸ H.loopless.irrefl _) (fun _ _ _ h1 h2 => h2 ▸ h1)

theorem coronaGraph_indepNum {U : Type*} [Fintype U] (H : SimpleGraph U) :
    (coronaGraph H).indepNum = Fintype.card U := by
  rw [coronaGraph_eq_vwcGraph]
  exact vwcGraph_indepNum (· = ·) H (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ h => h ▸ H.loopless.irrefl _) (fun _ _ _ h1 h2 => h2 ▸ h1)

theorem coronaGraph_isCoronaGraph {U : Type u} (H : SimpleGraph U) :
    IsCoronaGraph (coronaGraph H) :=
  ⟨U, H, ⟨SimpleGraph.Iso.refl⟩⟩

theorem coronaGraph_connected {U : Type*} {H : SimpleGraph U} (hH : H.Connected) :
    (coronaGraph H).Connected := by
  obtain ⟨u₀⟩ := hH.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(u₀, false), ?_⟩
  let emb : H →g coronaGraph H := { toFun := fun x => (x, false), map_rel' := fun h => h }
  have hbase : ∀ u : U, (coronaGraph H).Reachable (u₀, false) (u, false) := by
    intro u
    obtain ⟨w⟩ := hH u₀ u
    exact ⟨w.map emb⟩
  rintro ⟨u, b⟩
  cases b
  · exact hbase u
  · exact (hbase u).trans (SimpleGraph.Adj.reachable (show (coronaGraph H).Adj (u, false) (u, true) from rfl))

theorem indepPoly_coronaGraph {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] :
    indepPoly (coronaGraph H) =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U)),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U - S.card) := by
  rw [coronaGraph_eq_vwcGraph, indepPoly_vwcGraph]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hdc : downClosed (· = ·) S = S := by
    ext i
    simp [downClosed]
  rw [hdc]

/-- Evaluation identity for corona graphs:
    `I(H ∘ K₁; x) = ∑_{S ∈ I(H)} x^|S| (1 + x)^(|U| - |S|)`. -/
theorem eval_indepPoly_coronaGraph {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : ℕ) :
    (indepPoly (coronaGraph H)).eval x =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset U => H.IsIndepSet (S : Set U)),
        x ^ S.card * (1 + x) ^ (Fintype.card U - S.card) := by
  rw [indepPoly_coronaGraph, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X]

/-! ### Graph Operations: Disjoint Union and Join -/

/-- Disjoint union `G₁ ⊔ G₂` on `U₁ ⊕ U₂`. -/
def disjointUnion {U₁ U₂ : Type*} (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    SimpleGraph (U₁ ⊕ U₂) where
  Adj v w :=
    match v, w with
    | Sum.inl u₁, Sum.inl u₂ => G₁.Adj u₁ u₂
    | Sum.inr v₁, Sum.inr v₂ => G₂.Adj v₁ v₂
    | _, _ => False
  symm := ⟨by rintro (u₁ | v₁) (u₂ | v₂) h <;> simp_all [SimpleGraph.Adj.symm]⟩
  loopless := ⟨by
    rintro (u | v)
    · exact G₁.loopless.irrefl u
    · exact G₂.loopless.irrefl v⟩

/-- Graph join `G₁ ∨ G₂` on `U₁ ⊕ U₂` (all cross-edges added). -/
def graphJoin {U₁ U₂ : Type*} (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    SimpleGraph (U₁ ⊕ U₂) where
  Adj v w :=
    match v, w with
    | Sum.inl u₁, Sum.inl u₂ => G₁.Adj u₁ u₂
    | Sum.inr v₁, Sum.inr v₂ => G₂.Adj v₁ v₂
    | _, _ => True
  symm := ⟨by rintro (u₁ | v₁) (u₂ | v₂) h <;> simp_all [SimpleGraph.Adj.symm]⟩
  loopless := ⟨by
    rintro (u | v)
    · exact G₁.loopless.irrefl u
    · exact G₂.loopless.irrefl v⟩

theorem graphJoin_connected {U₁ U₂ : Type*} [Nonempty U₁] [Nonempty U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    (graphJoin G₁ G₂).Connected := by
  obtain ⟨u₀⟩ := ‹Nonempty U₁›
  obtain ⟨v₀⟩ := ‹Nonempty U₂›
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl u₀, ?_⟩
  rintro (u | v)
  · exact (SimpleGraph.Adj.reachable (show (graphJoin G₁ G₂).Adj (Sum.inl u₀) (Sum.inr v₀) from trivial)).trans
      (SimpleGraph.Adj.reachable (show (graphJoin G₁ G₂).Adj (Sum.inr v₀) (Sum.inl u) from trivial))
  · exact SimpleGraph.Adj.reachable (show (graphJoin G₁ G₂).Adj (Sum.inl u₀) (Sum.inr v) from trivial)

/-- Corona of a disjoint union multiplies independence polynomials. -/
theorem indepPoly_corona_disjointUnion {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    indepPoly (coronaGraph (disjointUnion G₁ G₂)) =
      indepPoly (coronaGraph G₁) * indepPoly (coronaGraph G₂) := by
  classical
  rw [indepPoly_coronaGraph, indepPoly_coronaGraph, indepPoly_coronaGraph, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let embL : U₁ ↪ U₁ ⊕ U₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : U₂ ↪ U₁ ⊕ U₂ := ⟨Sum.inr, Sum.inr_injective⟩
  refine Finset.sum_bij (fun S _ =>
    (Finset.univ.filter (fun u => Sum.inl u ∈ S),
     Finset.univ.filter (fun v => Sum.inr v ∈ S))) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
      exact hS ha hb (fun h => hab (Sum.inl_injective h))
    · rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
      exact hS ha hb (fun h => hab (Sum.inr_injective h))
  · intro S₁ _ S₂ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext (u | v)
    · simpa using Finset.ext_iff.mp h1 u
    · simpa using Finset.ext_iff.mp h2 v
  · rintro ⟨S₁, S₂⟩ hS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    obtain ⟨h1, h2⟩ := hS
    refine ⟨S₁.map embL ∪ S₂.map embR, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [SimpleGraph.isIndepSet_iff]
      rintro (a | a) ha (b | b) hb hab
      · simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image, Finset.mem_coe,
          embL, embR, Function.Embedding.coeFn_mk] at ha hb
        rcases ha with ⟨a', ha', hae⟩ | ⟨_, _, hae⟩
        · rcases hb with ⟨b', hb', hbe⟩ | ⟨_, _, hbe⟩
          · cases hae; cases hbe
            exact h1 ha' hb' (fun h => hab (by rw [h]))
          · cases hbe
        · cases hae
      · intro h; exact h
      · intro h; exact h
      · simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image, Finset.mem_coe,
          embL, embR, Function.Embedding.coeFn_mk] at ha hb
        rcases ha with ⟨_, _, hae⟩ | ⟨a', ha', hae⟩
        · cases hae
        · rcases hb with ⟨_, _, hbe⟩ | ⟨b', hb', hbe⟩
          · cases hbe
          · cases hae; cases hbe
            exact h2 ha' hb' (fun h => hab (by rw [h]))
    · ext x
      · simp [embL, embR]
      · simp [embL, embR]
  · intro S _
    have hdisj : Disjoint ((Finset.univ.filter (fun u => Sum.inl u ∈ S)).map embL)
                          ((Finset.univ.filter (fun v => Sum.inr v ∈ S)).map embR) := by
      rw [Finset.disjoint_left]
      rintro (u | v) h1 h2 <;> simp [embL, embR] at h1 h2
    have hunion :
        (Finset.univ.filter (fun u => Sum.inl u ∈ S)).map embL ∪
        (Finset.univ.filter (fun v => Sum.inr v ∈ S)).map embR = S := by
      ext (u | v) <;> simp [embL, embR]
    have hcard : S.card =
        (Finset.univ.filter (fun u => Sum.inl u ∈ S)).card +
        (Finset.univ.filter (fun v => Sum.inr v ∈ S)).card := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_map, Finset.card_map] at this
      exact this
    have hc1 : (Finset.univ.filter (fun u => Sum.inl u ∈ S)).card ≤ Fintype.card U₁ :=
      Finset.card_le_univ _
    have hc2 : (Finset.univ.filter (fun v => Sum.inr v ∈ S)).card ≤ Fintype.card U₂ :=
      Finset.card_le_univ _
    have hsub : Fintype.card (U₁ ⊕ U₂) - S.card =
        (Fintype.card U₁ - (Finset.univ.filter (fun u => Sum.inl u ∈ S)).card) +
        (Fintype.card U₂ - (Finset.univ.filter (fun v => Sum.inr v ∈ S)).card) := by
      rw [Fintype.card_sum, hcard]
      omega
    rw [hsub, hcard, pow_add, pow_add]
    ring

/-- Corona of a graph join satisfies the exact inclusion-exclusion polynomial identity. -/
theorem indepPoly_corona_graphJoin {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    indepPoly (coronaGraph (graphJoin G₁ G₂)) + (1 + Polynomial.X) ^ (Fintype.card U₁ + Fintype.card U₂) =
      (1 + Polynomial.X) ^ Fintype.card U₂ * indepPoly (coronaGraph G₁) +
      (1 + Polynomial.X) ^ Fintype.card U₁ * indepPoly (coronaGraph G₂) := by
  classical
  rw [indepPoly_coronaGraph, indepPoly_coronaGraph, indepPoly_coronaGraph]
  rw [Finset.mul_sum, Finset.mul_sum]
  let embL : U₁ ↪ U₁ ⊕ U₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : U₂ ↪ U₁ ⊕ U₂ := ⟨Sum.inr, Sum.inr_injective⟩
  let indJ := Finset.univ.powerset.filter (fun S : Finset (U₁ ⊕ U₂) => (graphJoin G₁ G₂).IsIndepSet (S : Set (U₁ ⊕ U₂)))
  let ind1 := Finset.univ.powerset.filter (fun S : Finset U₁ => G₁.IsIndepSet (S : Set U₁))
  let ind2 := Finset.univ.powerset.filter (fun S : Finset U₂ => G₂.IsIndepSet (S : Set U₂))
  let mapL : Finset U₁ ↪ Finset (U₁ ⊕ U₂) := ⟨Finset.map embL, Finset.map_injective embL⟩
  let mapR : Finset U₂ ↪ Finset (U₁ ⊕ U₂) := ⟨Finset.map embR, Finset.map_injective embR⟩
  let img1 := ind1.map mapL
  let img2 := ind2.map mapR
  have h1_eq :
      ∑ S ∈ ind1, (1 + Polynomial.X) ^ Fintype.card U₂ *
          ((Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U₁ - S.card)) =
      ∑ S ∈ img1, (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card (U₁ ⊕ U₂) - S.card) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [mapL, Function.Embedding.coeFn_mk, Finset.card_map, Fintype.card_sum]
    have hle : S.card ≤ Fintype.card U₁ := Finset.card_le_univ S
    have hexp : Fintype.card U₁ + Fintype.card U₂ - S.card = Fintype.card U₂ + (Fintype.card U₁ - S.card) := by omega
    rw [hexp, pow_add]
    ring
  have h2_eq :
      ∑ S ∈ ind2, (1 + Polynomial.X) ^ Fintype.card U₁ *
          ((Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U₂ - S.card)) =
      ∑ S ∈ img2, (Polynomial.X : Polynomial ℕ) ^ S.card *
          (1 + Polynomial.X) ^ (Fintype.card (U₁ ⊕ U₂) - S.card) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [mapR, Function.Embedding.coeFn_mk, Finset.card_map, Fintype.card_sum]
    have hle : S.card ≤ Fintype.card U₂ := Finset.card_le_univ S
    have hexp : Fintype.card U₁ + Fintype.card U₂ - S.card = Fintype.card U₁ + (Fintype.card U₂ - S.card) := by omega
    rw [hexp, pow_add]
    ring
  have hunion : indJ = img1 ∪ img2 := by
    ext S
    simp only [indJ, img1, img2, ind1, ind2, mapL, mapR, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hS
      by_cases hL : ∃ u, Sum.inl u ∈ S
      · left
        obtain ⟨u₀, hu₀⟩ := hL
        have hnoR : ∀ v, Sum.inr v ∉ S := fun v hv =>
          hS hu₀ hv (by simp) trivial
        refine ⟨Finset.univ.filter (fun u => Sum.inl u ∈ S), ?_, ?_⟩
        · rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
          exact hS ha hb (fun h => hab (Sum.inl_injective h))
        · ext (u | v)
          · simp [embL]
          · simp [embL, hnoR v]
      · right
        push Not at hL
        refine ⟨Finset.univ.filter (fun v => Sum.inr v ∈ S), ?_, ?_⟩
        · rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
          exact hS ha hb (fun h => hab (Sum.inr_injective h))
        · ext (u | v)
          · simp [embR, hL u]
          · simp [embR]
    · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · rw [SimpleGraph.isIndepSet_iff]
        rintro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embL, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hA ha hb (fun h => hxy (by rw [h]))
      · rw [SimpleGraph.isIndepSet_iff]
        rintro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embR, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hB ha hb (fun h => hxy (by rw [h]))
  have hinter : img1 ∩ img2 = {∅} := by
    ext S
    simp only [img1, img2, ind1, ind2, mapL, mapR, Finset.mem_inter, Finset.mem_map,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨A, _, rfl⟩, ⟨B, _, hAB⟩⟩
      ext (u | v)
      · have hmem := Finset.ext_iff.mp hAB (Sum.inl u)
        simp [embL, embR] at hmem
        simp [embL, hmem]
      · simp [embL]
    · rintro rfl
      refine ⟨⟨∅, by simp [SimpleGraph.isIndepSet_iff], by simp⟩,
              ⟨∅, by simp [SimpleGraph.isIndepSet_iff], by simp⟩⟩
  rw [h1_eq, h2_eq]
  have hsum := Finset.sum_union_inter (s₁ := img1) (s₂ := img2)
    (f := fun S : Finset (U₁ ⊕ U₂) =>
      (Polynomial.X : Polynomial ℕ) ^ S.card *
        (1 + Polynomial.X) ^ (Fintype.card (U₁ ⊕ U₂) - S.card))
  rw [← hunion, hinter, Finset.sum_singleton] at hsum
  have hconv :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (U₁ ⊕ U₂) => (graphJoin G₁ G₂).IsIndepSet (S : Set (U₁ ⊕ U₂))),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (U₁ ⊕ U₂) - S.card) =
      ∑ S ∈ indJ, (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (U₁ ⊕ U₂) - S.card) :=
    Finset.sum_congr (by ext S; simp [indJ]) (fun _ _ => rfl)
  rw [hconv]
  simpa [Fintype.card_sum] using hsum

/-- Corona of an empty graph `E_b` has independence polynomial `(1 + 2X)^b`. -/
theorem indepPoly_corona_bot {U : Type*} [Fintype U] :
    indepPoly (coronaGraph (⊥ : SimpleGraph U)) = (1 + 2 * Polynomial.X) ^ Fintype.card U := by
  classical
  rw [indepPoly_coronaGraph]
  have hconv :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset U => (⊥ : SimpleGraph U).IsIndepSet (S : Set U)),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U - S.card) =
      ∑ S ∈ (Finset.univ : Finset U).powerset,
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card U - S.card) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]
  rw [hconv]
  have hgen : ∀ A : Finset U,
      ∑ S ∈ A.powerset, (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (A.card - S.card) =
        (1 + 2 * Polynomial.X) ^ A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro t₁ ht₁ t₂ ht₂ h
          have h1 : a ∉ t₁ := fun hm => ha (Finset.mem_powerset.mp ht₁ hm)
          have h2 : a ∉ t₂ := fun hm => ha (Finset.mem_powerset.mp ht₂ hm)
          ext x
          by_cases hx : x = a
          · subst hx; simp [h1, h2]
          · have := Finset.ext_iff.mp h x
            simpa [Finset.mem_insert, hx] using this)]
        have h1 : ∑ S ∈ s.powerset, (Polynomial.X : Polynomial ℕ) ^ S.card *
              (1 + Polynomial.X) ^ ((insert a s).card - S.card) =
            (1 + Polynomial.X) * ∑ S ∈ s.powerset,
              (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ']
          ring
        have h2 : ∑ S ∈ s.powerset, (Polynomial.X : Polynomial ℕ) ^ (insert a S).card *
              (1 + Polynomial.X) ^ ((insert a s).card - (insert a S).card) =
            Polynomial.X * ∑ S ∈ s.powerset,
              (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hat : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS hm)
          rw [Finset.card_insert_of_notMem hat, Finset.card_insert_of_notMem ha,
            Nat.succ_sub_succ, pow_succ']
          ring
        rw [h1, h2, ih, Finset.card_insert_of_notMem ha, pow_succ']
        ring
      · rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rw [Finset.mem_image] at ht₂
        obtain ⟨u, _, rfl⟩ := ht₂
        exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))
  simpa using hgen Finset.univ

/-- Corona of a complete graph `K_d` (`d ≥ 1`) has independence polynomial
    `(1 + X)^(d - 1) * (1 + (d + 1) * X)`. -/
theorem indepPoly_corona_top {d : ℕ} (hd : 1 ≤ d) :
    indepPoly (coronaGraph (⊤ : SimpleGraph (Fin d))) =
      (1 + Polynomial.X) ^ (d - 1) * (1 + Polynomial.C (d + 1) * Polynomial.X) := by
  classical
  rw [indepPoly_coronaGraph]
  have hconv :
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin d) => (⊤ : SimpleGraph (Fin d)).IsIndepSet (S : Set (Fin d))),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (Fin d) - S.card) =
      ∑ S ∈ insert ∅ (Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))),
        (Polynomial.X : Polynomial ℕ) ^ S.card * (1 + Polynomial.X) ^ (Fintype.card (Fin d) - S.card) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ]
    constructor
    · intro hS
      by_cases hemp : S = ∅
      · exact Or.inl hemp
      · right
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        refine ⟨i, ?_⟩
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hi
        · intro hj
          by_contra hne
          exact hS hj hi hne hne
    · rintro (rfl | ⟨i, rfl⟩)
      · simp [SimpleGraph.isIndepSet_iff]
      · simp [SimpleGraph.isIndepSet_iff]
  rw [hconv, Finset.sum_insert (by simp), Finset.sum_image (by
    intro i _ j _ h
    exact Finset.singleton_injective h)]
  simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, Fintype.card_fin,
    Finset.card_singleton, pow_one, Finset.sum_const, Finset.card_univ]
  have hpow : (1 + Polynomial.X : Polynomial ℕ) ^ d =
      (1 + Polynomial.X) ^ (d - 1) * (1 + Polynomial.X) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hpow, map_add, map_one]
  have hC : (d : Polynomial ℕ) = Polynomial.C d := rfl
  rw [← hC]
  ring

/-! ### Verified Kronecker Substitution and Binary-Tree Unpacking Engine -/

/-- Exact coefficient recovery from base-`B` evaluation (`Kronecker substitution`). -/
theorem coeff_eq_eval_div_mod (p : Polynomial ℕ) (B : ℕ) (hbound : p.eval 1 < B) (k : ℕ) :
    p.coeff k = (p.eval B / B ^ k) % B := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hbound
  have hcoeff_le : ∀ i, p.coeff i ≤ p.eval 1 := by
    intro i
    by_cases hi : i < p.natDegree + 1
    · rw [Polynomial.eval_eq_sum_range]
      have hterm : p.coeff i = p.coeff i * 1 ^ i := by simp
      rw [hterm]
      exact Finset.single_le_sum (f := fun j => p.coeff j * 1 ^ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      omega
  have hcoeff_lt : ∀ i, p.coeff i < B := fun i => lt_of_le_of_lt (hcoeff_le i) hbound
  set N := max (p.natDegree + 1) (k + 1)
  have hdeg : p.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hkN : k < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have heval : p.eval B = ∑ i ∈ Finset.range N, p.coeff i * B ^ i :=
    Polynomial.eval_eq_sum_range' hdeg B
  have hsplit1 : Finset.range N = Finset.range (k + 1) ∪ Finset.Ico (k + 1) N := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) N) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [heval, hsplit1, Finset.sum_union hdisj1, Finset.sum_range_succ]
  set lo := ∑ i ∈ Finset.range k, p.coeff i * B ^ i
  set hi_sum := ∑ i ∈ Finset.Ico (k + 1) N, p.coeff i * B ^ i
  have hlo_lt : lo < B ^ k := by
    rcases k with _ | k'
    · simp [lo]
    · have h1 : lo ≤ (∑ i ∈ Finset.range (k' + 1), p.coeff i) * B ^ k' := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos hi')
      have h2 : ∑ i ∈ Finset.range (k' + 1), p.coeff i ≤ p.eval 1 := by
        rw [Polynomial.eval_eq_sum_range' hdeg 1]
        have hsub : Finset.range (k' + 1) ⊆ Finset.range N :=
          Finset.range_mono (by omega)
        calc ∑ i ∈ Finset.range (k' + 1), p.coeff i
            = ∑ i ∈ Finset.range (k' + 1), p.coeff i * 1 ^ i := by simp
          _ ≤ ∑ i ∈ Finset.range N, p.coeff i * 1 ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have h3 : (∑ i ∈ Finset.range (k' + 1), p.coeff i) < B := lt_of_le_of_lt h2 hbound
      have h4 : (∑ i ∈ Finset.range (k' + 1), p.coeff i) * B ^ k' < B * B ^ k' :=
        Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos hB_pos)
      rw [← pow_succ'] at h4
      exact lt_of_le_of_lt h1 h4
  have hhi_dvd : ∃ q, hi_sum = B ^ k * (B * q) := by
    refine ⟨∑ i ∈ Finset.Ico (k + 1) N, p.coeff i * B ^ (i - (k + 1)), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpow : B ^ i = B ^ k * (B * B ^ (i - (k + 1))) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  obtain ⟨q, hq⟩ := hhi_dvd
  have hBk_pos : 0 < B ^ k := Nat.pow_pos hB_pos
  have hcomb : lo + p.coeff k * B ^ k + hi_sum = lo + B ^ k * (p.coeff k + B * q) := by
    rw [hq]; ring
  rw [hcomb, Nat.add_mul_div_left _ _ hBk_pos, Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcoeff_lt k)]

/-- Pure bit-shift binary-tree unpacking of `len` base-`2^W` digits from a packed `ℕ`.
    Uses zero `Nat.div` / `Nat.mod` — only GMP-native `>>>`, `<<<`, and `-`. -/
def unpackTree (W : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, n => [n - ((n >>> W) <<< W)]
  | len + 2, n =>
    let half := (len + 2) / 2
    let shift := W * half
    let hi := n >>> shift
    let lo := n - (hi <<< shift)
    unpackTree W half lo ++ unpackTree W (len + 2 - half) hi
termination_by len => len
decreasing_by
  · omega
  · omega

theorem sub_shiftRight_shiftLeft_eq_mod (n k : ℕ) :
    n - ((n >>> k) <<< k) = n % 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h := Nat.mod_add_div n (2 ^ k)
  have hc : 2 ^ k * (n / 2 ^ k) = (n / 2 ^ k) * 2 ^ k := mul_comm _ _
  omega

theorem unpackTree_length (W len n : ℕ) : (unpackTree W len n).length = len := by
  induction len using Nat.strong_induction_on generalizing n with
  | h len ih =>
    match len with
    | 0 => simp [unpackTree]
    | 1 => simp [unpackTree]
    | m + 2 =>
      unfold unpackTree
      simp only [List.length_append]
      have h1 : (m + 2) / 2 < m + 2 := by omega
      have h2 : m + 2 - (m + 2) / 2 < m + 2 := by omega
      rw [ih _ h1, ih _ h2]
      omega

theorem mod_pow_div_pow_mod (W half i n : ℕ) (hi : i < half) :
    ((n % 2 ^ (W * half)) / 2 ^ (W * i)) % 2 ^ W = (n / 2 ^ (W * i)) % 2 ^ W := by
  have hdecomp : 2 ^ (W * half) = 2 ^ (W * i) * (2 ^ W * 2 ^ (W * (half - i - 1))) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have : W * i + (W + W * (half - i - 1)) = W * half := by
      have h1 : i + (1 + (half - i - 1)) = half := by omega
      calc W * i + (W + W * (half - i - 1))
          = W * i + (W * 1 + W * (half - i - 1)) := by ring
        _ = W * (i + (1 + (half - i - 1))) := by ring
        _ = W * half := by rw [h1]
    exact this.symm
  have hpos : 0 < 2 ^ (W * i) := Nat.pow_pos (by omega)
  have hmod := (Nat.mod_add_div n (2 ^ (W * half))).symm
  symm
  calc (n / 2 ^ (W * i)) % 2 ^ W
      = ((n % 2 ^ (W * half) + 2 ^ (W * half) * (n / 2 ^ (W * half))) / 2 ^ (W * i)) % 2 ^ W := by
          rw [← hmod]
    _ = ((n % 2 ^ (W * half) + 2 ^ (W * i) * (2 ^ W * (2 ^ (W * (half - i - 1)) * (n / 2 ^ (W * half))))) /
          2 ^ (W * i)) % 2 ^ W := by
          rw [hdecomp]; ring_nf
    _ = ((n % 2 ^ (W * half)) / 2 ^ (W * i) + 2 ^ W * (2 ^ (W * (half - i - 1)) * (n / 2 ^ (W * half)))) %
          2 ^ W := by
          rw [Nat.add_mul_div_left _ _ hpos]
    _ = ((n % 2 ^ (W * half)) / 2 ^ (W * i)) % 2 ^ W := by
          rw [Nat.add_mul_mod_self_left]

theorem unpackTree_getElem (W len n i : ℕ) (hi : i < len) :
    (unpackTree W len n)[i]'(by rw [unpackTree_length]; exact hi) =
      (n / (2 ^ W) ^ i) % (2 ^ W) := by
  induction len using Nat.strong_induction_on generalizing n i with
  | h len ih =>
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [unpackTree, List.getElem_cons_zero, pow_zero, Nat.div_one]
      exact sub_shiftRight_shiftLeft_eq_mod n W
    | m + 2 =>
      unfold unpackTree
      dsimp only
      have h1 : (m + 2) / 2 < m + 2 := by omega
      have h2 : m + 2 - (m + 2) / 2 < m + 2 := by omega
      have hlen1 : (unpackTree W ((m + 2) / 2) (n - (n >>> (W * ((m + 2) / 2)) <<< (W * ((m + 2) / 2))))).length =
          (m + 2) / 2 := unpackTree_length W ((m + 2) / 2) _
      by_cases hilt : i < (m + 2) / 2
      · rw [List.getElem_append_left (by rw [hlen1]; exact hilt)]
        rw [ih ((m + 2) / 2) h1 _ i hilt]
        rw [sub_shiftRight_shiftLeft_eq_mod, ← pow_mul]
        exact mod_pow_div_pow_mod W ((m + 2) / 2) i n hilt
      · rw [List.getElem_append_right (by rw [hlen1]; omega)]
        have hij : i - (m + 2) / 2 < m + 2 - (m + 2) / 2 := by omega
        simp only [hlen1]
        rw [ih (m + 2 - (m + 2) / 2) h2 _ (i - (m + 2) / 2) hij]
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 2
        have : W * ((m + 2) / 2) + W * (i - (m + 2) / 2) = W * i := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
        rw [this]

/-- Extract strict interior peak indices of a list `[c_0, c_1, ..., c_m]`. -/
def findPeaksAux : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | _, _, [_] => []
  | idx, prev, curr :: next :: rest =>
    let tail := findPeaksAux (idx + 1) curr (next :: rest)
    if prev < curr && next < curr then idx :: tail else tail

def findPeaks : List ℕ → List ℕ
  | [] => []
  | c0 :: rest => findPeaksAux 1 c0 rest

/-- Extract strict interior dip indices of a list `[c_0, c_1, ..., c_m]`. -/
def findDipsAux : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | _, _, [_] => []
  | idx, prev, curr :: next :: rest =>
    let tail := findDipsAux (idx + 1) curr (next :: rest)
    if curr < prev && curr < next then idx :: tail else tail

def findDips : List ℕ → List ℕ
  | [] => []
  | c0 :: rest => findDipsAux 1 c0 rest

/-- Extract log-concavity failure indices `k` (`c_k^2 < c_{k-1} * c_{k+1}`) of `[c_0, ..., c_m]`. -/
def findLCFailsAux : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | _, _, [_] => []
  | idx, prev, curr :: next :: rest =>
    let tail := findLCFailsAux (idx + 1) curr (next :: rest)
    if curr * curr < prev * next then idx :: tail else tail

def findLCFails : List ℕ → List ℕ
  | [] => []
  | c0 :: rest => findLCFailsAux 1 c0 rest

private theorem mem_findPeaksAux_iff (idx prev : ℕ) (l : List ℕ) (k : ℕ) :
    k ∈ findPeaksAux idx prev l ↔
      ∃ j : ℕ, ∃ hj : j + 1 < l.length,
        k = idx + j ∧
        (if _h0 : j = 0 then prev else l[j - 1]'(by omega)) < l[j]'(by omega) ∧
        l[j + 1]'hj < l[j]'(by omega) := by
  induction l generalizing idx prev with
  | nil => simp [findPeaksAux]
  | cons a t ih =>
    cases t with
    | nil => simp [findPeaksAux]
    | cons b rest =>
      simp only [findPeaksAux, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hcond : prev < a ∧ b < a
      · rw [if_pos hcond, List.mem_cons, ih (idx + 1) a]
        constructor
        · rintro (rfl | ⟨j, hj, rfl, hL, hR⟩)
          · exact ⟨0, by simp, by omega, hcond.1, hcond.2⟩
          · refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_, ?_⟩
            · cases j with
              | zero => simpa using hL
              | succ j' => simpa using hL
            · simpa using hR
        · rintro ⟨j, hj, rfl, hL, hR⟩
          cases j with
          | zero => left; omega
          | succ j' =>
            right
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_, ?_⟩
            · cases j' with
              | zero => simpa using hL
              | succ j'' => simpa using hL
            · simpa using hR
      · rw [if_neg hcond, ih (idx + 1) a]
        constructor
        · rintro ⟨j, hj, rfl, hL, hR⟩
          refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_, ?_⟩
          · cases j with
            | zero => simpa using hL
            | succ j' => simpa using hL
          · simpa using hR
        · rintro ⟨j, hj, rfl, hL, hR⟩
          cases j with
          | zero =>
            simp only [↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at hL hR
            exact (hcond ⟨hL, hR⟩).elim
          | succ j' =>
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_, ?_⟩
            · cases j' with
              | zero => simpa using hL
              | succ j'' => simpa using hL
            · simpa using hR

private theorem mem_findDipsAux_iff (idx prev : ℕ) (l : List ℕ) (k : ℕ) :
    k ∈ findDipsAux idx prev l ↔
      ∃ j : ℕ, ∃ hj : j + 1 < l.length,
        k = idx + j ∧
        l[j]'(by omega) < (if _h0 : j = 0 then prev else l[j - 1]'(by omega)) ∧
        l[j]'(by omega) < l[j + 1]'hj := by
  induction l generalizing idx prev with
  | nil => simp [findDipsAux]
  | cons a t ih =>
    cases t with
    | nil => simp [findDipsAux]
    | cons b rest =>
      simp only [findDipsAux, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hcond : a < prev ∧ a < b
      · rw [if_pos hcond, List.mem_cons, ih (idx + 1) a]
        constructor
        · rintro (rfl | ⟨j, hj, rfl, hL, hR⟩)
          · exact ⟨0, by simp, by omega, hcond.1, hcond.2⟩
          · refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_, ?_⟩
            · cases j with
              | zero => simpa using hL
              | succ j' => simpa using hL
            · simpa using hR
        · rintro ⟨j, hj, rfl, hL, hR⟩
          cases j with
          | zero => left; omega
          | succ j' =>
            right
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_, ?_⟩
            · cases j' with
              | zero => simpa using hL
              | succ j'' => simpa using hL
            · simpa using hR
      · rw [if_neg hcond, ih (idx + 1) a]
        constructor
        · rintro ⟨j, hj, rfl, hL, hR⟩
          refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_, ?_⟩
          · cases j with
            | zero => simpa using hL
            | succ j' => simpa using hL
          · simpa using hR
        · rintro ⟨j, hj, rfl, hL, hR⟩
          cases j with
          | zero =>
            simp only [↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at hL hR
            exact (hcond ⟨hL, hR⟩).elim
          | succ j' =>
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_, ?_⟩
            · cases j' with
              | zero => simpa using hL
              | succ j'' => simpa using hL
            · simpa using hR

private theorem mem_findLCFailsAux_iff (idx prev : ℕ) (l : List ℕ) (k : ℕ) :
    k ∈ findLCFailsAux idx prev l ↔
      ∃ j : ℕ, ∃ hj : j + 1 < l.length,
        k = idx + j ∧
        l[j]'(by omega) * l[j]'(by omega) <
          (if _h0 : j = 0 then prev else l[j - 1]'(by omega)) * l[j + 1]'hj := by
  induction l generalizing idx prev with
  | nil => simp [findLCFailsAux]
  | cons a t ih =>
    cases t with
    | nil => simp [findLCFailsAux]
    | cons b rest =>
      simp only [findLCFailsAux]
      by_cases hcond : a * a < prev * b
      · rw [if_pos hcond, List.mem_cons, ih (idx + 1) a]
        constructor
        · rintro (rfl | ⟨j, hj, rfl, hlc⟩)
          · exact ⟨0, by simp, by omega, hcond⟩
          · refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_⟩
            cases j with
            | zero => simpa using hlc
            | succ j' => simpa using hlc
        · rintro ⟨j, hj, rfl, hlc⟩
          cases j with
          | zero => left; omega
          | succ j' =>
            right
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_⟩
            cases j' with
            | zero => simpa using hlc
            | succ j'' => simpa using hlc
      · rw [if_neg hcond, ih (idx + 1) a]
        constructor
        · rintro ⟨j, hj, rfl, hlc⟩
          refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_⟩
          cases j with
          | zero => simpa using hlc
          | succ j' => simpa using hlc
        · rintro ⟨j, hj, rfl, hlc⟩
          cases j with
          | zero =>
            simp only [↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at hlc
            exact (hcond hlc).elim
          | succ j' =>
            refine ⟨j', by simp only [List.length_cons] at hj ⊢; omega, by omega, ?_⟩
            cases j' with
            | zero => simpa using hlc
            | succ j'' => simpa using hlc

/-- Master bridge: `findPeaks (unpackTree W (m+1) (p.eval (2^W)))` finds the EXACT set of
    strict interior peaks of `p`. -/
theorem mem_findPeaks_unpackTree_iff (p : Polynomial ℕ) (W m : ℕ)
    (hdeg : p.natDegree = m) (hbound : p.eval 1 < 2 ^ W) (k : ℕ) :
    k ∈ findPeaks (unpackTree W (m + 1) (p.eval (2 ^ W))) ↔ StrictPeakAt p k := by
  have hlen : (unpackTree W (m + 1) (p.eval (2 ^ W))).length = m + 1 :=
    unpackTree_length W (m + 1) _
  have hget : ∀ i (hi : i < m + 1),
      (unpackTree W (m + 1) (p.eval (2 ^ W)))[i]'(by rw [hlen]; exact hi) = p.coeff i := by
    intro i hi
    rw [unpackTree_getElem W (m + 1) _ i hi]
    exact (coeff_eq_eval_div_mod p (2 ^ W) hbound i).symm
  cases hcs : unpackTree W (m + 1) (p.eval (2 ^ W)) with
  | nil => rw [hcs] at hlen; simp at hlen
  | cons c0 rest =>
    rw [findPeaks, mem_findPeaksAux_iff]
    have hrlen : rest.length = m := by rw [hcs] at hlen; simpa using hlen
    have hrest_get : ∀ i (hi : i < m),
        rest[i]'(by rw [hrlen]; exact hi) = p.coeff (i + 1) := by
      intro i hi
      have := hget (i + 1) (by omega)
      simpa [hcs] using this
    have hc0 : c0 = p.coeff 0 := by
      have := hget 0 (by omega)
      simpa [hcs] using this
    constructor
    · rintro ⟨j, hj, rfl, hL, hR⟩
      have hjm : j + 1 < m := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · cases j with
        | zero =>
          simp only [↓reduceDIte, Nat.add_zero, Nat.sub_self] at hL ⊢
          rwa [hc0, hrest_get 0 (by omega)] at hL
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at hL ⊢
          rw [hrest_get j' (by omega), hrest_get (j' + 1) (by omega)] at hL
          have h1 : 1 + (j' + 1) - 1 = j' + 1 := by omega
          have h2 : 1 + (j' + 1) = j' + 1 + 1 := by omega
          rw [h1, h2]
          exact hL
      · rw [hrest_get (j + 1) hjm, hrest_get j (by omega)] at hR
        have h1 : 1 + j + 1 = j + 1 + 1 := by omega
        have h2 : 1 + j = j + 1 := by omega
        rwa [h1, h2]
    · rintro ⟨hk1, hkm, hL, hR⟩
      refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
      · by_cases hk_eq : k = 1
        · subst hk_eq
          simp only [Nat.sub_self, ↓reduceDIte, hc0, hrest_get 0 (by omega)]
          exact hL
        · have hne : k - 1 ≠ 0 := by omega
          rw [dif_neg hne, hrest_get (k - 1 - 1) (by omega), hrest_get (k - 1) (by omega)]
          have h1 : k - 1 - 1 + 1 = k - 1 := by omega
          have h2 : k - 1 + 1 = k := by omega
          rw [h1, h2]
          exact hL
      · have h1 : k - 1 + 1 = k := by omega
        rw [hrest_get (k - 1 + 1) (by omega), hrest_get (k - 1) (by omega), h1]
        exact hR

/-- Master bridge: `findDips (unpackTree W (m+1) (p.eval (2^W)))` finds the EXACT set of
    strict interior dips of `p`. -/
theorem mem_findDips_unpackTree_iff (p : Polynomial ℕ) (W m : ℕ)
    (hdeg : p.natDegree = m) (hbound : p.eval 1 < 2 ^ W) (k : ℕ) :
    k ∈ findDips (unpackTree W (m + 1) (p.eval (2 ^ W))) ↔ StrictDipAt p k := by
  have hlen : (unpackTree W (m + 1) (p.eval (2 ^ W))).length = m + 1 :=
    unpackTree_length W (m + 1) _
  have hget : ∀ i (hi : i < m + 1),
      (unpackTree W (m + 1) (p.eval (2 ^ W)))[i]'(by rw [hlen]; exact hi) = p.coeff i := by
    intro i hi
    rw [unpackTree_getElem W (m + 1) _ i hi]
    exact (coeff_eq_eval_div_mod p (2 ^ W) hbound i).symm
  cases hcs : unpackTree W (m + 1) (p.eval (2 ^ W)) with
  | nil => rw [hcs] at hlen; simp at hlen
  | cons c0 rest =>
    rw [findDips, mem_findDipsAux_iff]
    have hrlen : rest.length = m := by rw [hcs] at hlen; simpa using hlen
    have hrest_get : ∀ i (hi : i < m),
        rest[i]'(by rw [hrlen]; exact hi) = p.coeff (i + 1) := by
      intro i hi
      have := hget (i + 1) (by omega)
      simpa [hcs] using this
    have hc0 : c0 = p.coeff 0 := by
      have := hget 0 (by omega)
      simpa [hcs] using this
    constructor
    · rintro ⟨j, hj, rfl, hL, hR⟩
      have hjm : j + 1 < m := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · cases j with
        | zero =>
          simp only [↓reduceDIte, Nat.add_zero, Nat.sub_self] at hL ⊢
          rwa [hc0, hrest_get 0 (by omega)] at hL
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at hL ⊢
          rw [hrest_get j' (by omega), hrest_get (j' + 1) (by omega)] at hL
          have h1 : 1 + (j' + 1) - 1 = j' + 1 := by omega
          have h2 : 1 + (j' + 1) = j' + 1 + 1 := by omega
          rw [h1, h2]
          exact hL
      · rw [hrest_get (j + 1) hjm, hrest_get j (by omega)] at hR
        have h1 : 1 + j + 1 = j + 1 + 1 := by omega
        have h2 : 1 + j = j + 1 := by omega
        rwa [h1, h2]
    · rintro ⟨hk1, hkm, hL, hR⟩
      refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
      · by_cases hk_eq : k = 1
        · subst hk_eq
          simp only [Nat.sub_self, ↓reduceDIte, hc0, hrest_get 0 (by omega)]
          exact hL
        · have hne : k - 1 ≠ 0 := by omega
          rw [dif_neg hne, hrest_get (k - 1 - 1) (by omega), hrest_get (k - 1) (by omega)]
          have h1 : k - 1 - 1 + 1 = k - 1 := by omega
          have h2 : k - 1 + 1 = k := by omega
          rw [h1, h2]
          exact hL
      · have h1 : k - 1 + 1 = k := by omega
        rw [hrest_get (k - 1 + 1) (by omega), hrest_get (k - 1) (by omega), h1]
        exact hR

/-- Master bridge: `findLCFails (unpackTree W (m+1) (p.eval (2^W)))` finds the EXACT set of
    log-concavity failure indices `1 ≤ k < m` of `p`. -/
theorem mem_findLCFails_unpackTree_iff (p : Polynomial ℕ) (W m : ℕ)
    (hdeg : p.natDegree = m) (hbound : p.eval 1 < 2 ^ W) (k : ℕ) :
    k ∈ findLCFails (unpackTree W (m + 1) (p.eval (2 ^ W))) ↔
      1 ≤ k ∧ k < m ∧ (p.coeff k) ^ 2 < p.coeff (k - 1) * p.coeff (k + 1) := by
  have hlen : (unpackTree W (m + 1) (p.eval (2 ^ W))).length = m + 1 :=
    unpackTree_length W (m + 1) _
  have hget : ∀ i (hi : i < m + 1),
      (unpackTree W (m + 1) (p.eval (2 ^ W)))[i]'(by rw [hlen]; exact hi) = p.coeff i := by
    intro i hi
    rw [unpackTree_getElem W (m + 1) _ i hi]
    exact (coeff_eq_eval_div_mod p (2 ^ W) hbound i).symm
  cases hcs : unpackTree W (m + 1) (p.eval (2 ^ W)) with
  | nil => rw [hcs] at hlen; simp at hlen
  | cons c0 rest =>
    rw [findLCFails, mem_findLCFailsAux_iff]
    have hrlen : rest.length = m := by rw [hcs] at hlen; simpa using hlen
    have hrest_get : ∀ i (hi : i < m),
        rest[i]'(by rw [hrlen]; exact hi) = p.coeff (i + 1) := by
      intro i hi
      have := hget (i + 1) (by omega)
      simpa [hcs] using this
    have hc0 : c0 = p.coeff 0 := by
      have := hget 0 (by omega)
      simpa [hcs] using this
    constructor
    · rintro ⟨j, hj, rfl, hlc⟩
      have hjm : j + 1 < m := by omega
      refine ⟨by omega, by omega, ?_⟩
      cases j with
      | zero =>
        simp only [↓reduceDIte, Nat.add_zero, Nat.sub_self, sq] at hlc ⊢
        rw [hc0, hrest_get 0 (by omega), hrest_get 1 (by omega)] at hlc
        exact hlc
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, sq] at hlc ⊢
        rw [hrest_get j' (by omega), hrest_get (j' + 1) (by omega),
          hrest_get (j' + 2) (by omega)] at hlc
        have h1 : 1 + (j' + 1) = j' + 1 + 1 := by omega
        have h2 : 1 + (j' + 1) - 1 = j' + 1 := by omega
        have h3 : 1 + (j' + 1) + 1 = j' + 2 + 1 := by omega
        rw [h2, h3, h1]
        exact hlc
    · rintro ⟨hk1, hkm, hlc⟩
      refine ⟨k - 1, by omega, by omega, ?_⟩
      rw [sq] at hlc
      by_cases hk_eq : k = 1
      · subst hk_eq
        simp only [Nat.sub_self, ↓reduceDIte, hc0, hrest_get 0 (by omega),
          hrest_get 1 (by omega)]
        exact hlc
      · have hne : k - 1 ≠ 0 := by omega
        rw [dif_neg hne, hrest_get (k - 1 - 1) (by omega), hrest_get (k - 1) (by omega),
          hrest_get (k - 1 + 1) (by omega)]
        have h1 : k - 1 - 1 + 1 = k - 1 := by omega
        have h2 : k - 1 + 1 = k := by omega
        have h3 : k - 1 + 1 + 1 = k + 1 := by omega
        rw [h1, h3, h2]
        exact hlc

/-- Single base-`2^W` digit extraction at index `k` using pure bit-shifts. -/
def coeffAt (W val k : ℕ) : ℕ :=
  let s := val >>> (W * k)
  s - ((s >>> W) <<< W)

theorem coeffAt_eval_eq_coeff (p : Polynomial ℕ) (W : ℕ) (hbound : p.eval 1 < 2 ^ W) (k : ℕ) :
    coeffAt W (p.eval (2 ^ W)) k = p.coeff k := by
  unfold coeffAt
  rw [sub_shiftRight_shiftLeft_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  exact (coeff_eq_eval_div_mod p (2 ^ W) hbound k).symm

end Conjectures.VWC
