import RationalWitness

/-! # Trace-normalized product hulls, including the empty retained subsystem -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit WBBoundary.Attainment WBBoundary.Marginals
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Rational
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {S : Finset ι}
  {A : Matrix β α ℂ} {X : Operator ι β}

variable {L : Set (Setoid ι)} {r : ℕ} {W : Operator ι β} {z s : ℝ}

def separable (β : Type) [Fintype β] (L : Set (Setoid ι)) :=
  convexHull ℝ (Attainment.units β L)

def Robust (X : Operator ι β) (L : Set (Setoid ι)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ B : Operator ι β, B.IsHermitian → B.trace = 0 →
    ‖B‖ ≤ δ → X + B ∈ separable β L

omit [Nonempty β] in
theorem empty_hull [IsEmpty ι] (hL : L.Nonempty) (ht : X.trace = 1) :
    X ∈ separable β L := by
  obtain ⟨π,hπ⟩ := hL
  let u : Word ι β := isEmptyElim
  have : Subsingleton (Word ι β) := ⟨fun _ _ => funext (fun i => isEmptyElim i)⟩
  have he : proj (basisWord u) = X := by
    ext i j
    rw [Subsingleton.elim i u,Subsingleton.elim j u]
    rw [trace,Fintype.sum_subsingleton _ u,diag_apply] at ht
    simp [proj,basis_entry,ht]
  have hn : ‖basisWord u‖ = 1 := by
    have hh := (proj_trace (basisWord u)).symm.trans ((congrArg Matrix.trace he).trans ht)
    have h' : ‖basisWord u‖ ^ 2 = 1 := by exact_mod_cast hh
    nlinarith [norm_nonneg (basisWord u)]
  exact subset_convexHull ℝ _ ⟨π,hπ,_,basis_product u π,hn,he⟩

omit [Nonempty β] in
theorem normalized_hull (hL : L.Nonempty) (ht : X.trace = 1) (hx : X ∈ tested β L) :
    X ∈ separable β L := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact empty_hull hL ht
  | inr h =>
    obtain ⟨q⟩ := h
    rw [separable,← slice_eq q]
    exact ⟨hx,ht⟩

omit [Nonempty β] in
theorem robust_hull (hL : L.Nonempty) (ht : X.trace = 1) (hz : 0 < z)
    (hx : ∀ B : Operator ι β, B.IsHermitian → ‖B‖ ≤ z → X + B ∈ tested β L) :
    Robust X L := by
  refine ⟨z,hz,fun B hh hb h => normalized_hull hL ?_ (hx B hh h)⟩
  rw [trace_add,hb,ht,add_zero]

omit [DecidableEq β] [Nonempty β] in
theorem Robust.mem (h : Robust X L) : X ∈ separable β L := by
  obtain ⟨δ,hδ,h⟩ := h
  simpa using h 0 PosSemidef.zero.isHermitian (trace_zero _ _) (by simpa using hδ.le)

omit [Nonempty β] in
theorem noisy_hull (h : Profile r X W z s) :
    ∀ L, X ∈ separable β L ↔ Allowed r L := by
  intro L
  refine ⟨fun hx => (h.tests L).mp (hull_le hx),?_⟩
  intro hl
  have hne : L.Nonempty := by obtain ⟨π,hπ,_⟩ := hl; exact ⟨π,hπ⟩
  exact normalized_hull hne h.trace ((h.tests L).mpr hl)

structure Certificate (r : ℕ) (X W : Operator ι β) : Prop where
  rational : Entries X
  rational_witness : Entries W
  state : X.PosDef ∧ X.trace = 1 ∧ Werner X
  tests : ∀ L, X ∈ separable β L ↔ Allowed r L
  robust : ∀ L, Allowed r L → Robust X L
  witness : W.IsHermitian ∧ Werner W ∧ (X*W).trace.re < 0 ∧
    ∀ L, ¬ Allowed r L → ∀ T ∈ separable β L, 0 ≤ (T*W).trace.re
  strict : ∀ S : Finset ι, (pt S X).PosDef
  marginals : ∀ S : Finset ι, S ≠ univ →
    let T := marginal S X
    T.PosDef ∧ T.trace = 1 ∧ Werner T ∧ ∀ L : Set (Setoid ↥S), L.Nonempty → Robust T L

omit [Nonempty β] in
theorem certificate_of_profile {U : Operator ι β} (h : Profile r X W z s)
    (hx : Entries X) (hw : Entries W) (he : X = mix U (white ι β) z)
    (hI : 0 < z * whiteRad ι β ∧ ∀ L, Allowed r L →
      ∀ B : Operator ι β, B.IsHermitian → ‖B‖ ≤ z * whiteRad ι β → X + B ∈ tested β L)
    (hR : Regular U z) : Certificate r X W := by
  refine ⟨hx,hw,⟨h.positive,h.trace,h.invariant⟩,noisy_hull h,?_,
    ⟨h.observable,h.invariant_obs,?_,?_⟩,?_,?_⟩
  · intro L hL
    have hne : L.Nonempty := by obtain ⟨π,hπ,_⟩ := hL; exact ⟨π,hπ⟩
    exact robust_hull hne h.trace hI.1 (hI.2 L hL)
  · exact h.margin.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.noise.1)
      (sq_pos_of_pos h.signal))
  · exact fun L hL T ht => h.valid L (allowed_not.mp hL) T (hull_le ht)
  · rw [he]
    exact hR.strict
  rw [he]
  intro S hs
  obtain ⟨hz,ht,hv,hp,H⟩ := hR.interior S hs
  exact ⟨hp,ht,hv,fun L hL => robust_hull hL ht hz (H L hL)⟩

end WBBoundary.Rational
