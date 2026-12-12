import TraceHull

/-! # Attainment at bounded trace and a Werner minimizer -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

def bounded (β : Type) [Fintype β] (L : Set (Setoid ι)) (M : ℝ) : Set (Operator ι β) :=
  {X | X ∈ tested β L ∧ X.trace.re ≤ M}

omit [DecidableEq β] [Nonempty β] in
theorem compact_bounded (q : ι) {M : ℝ} (hM : 0 ≤ M) : IsCompact (bounded β L M) := by
  let f : ℝ × Operator ι β → Operator ι β := fun p => p.1 • p.2
  have he : bounded β L M = insert 0 (f '' (Set.Icc 0 M ×ˢ slice β L)) := by
    ext X
    constructor
    · rintro ⟨hx,hb⟩
      rcases tested_le q hx with h | ⟨t,ht,U,hu,hU,rfl⟩
      · exact Or.inl h
      rw [trace_smul,hU,Complex.real_smul,mul_one,Complex.ofReal_re] at hb
      exact Or.inr ⟨(t,U),⟨⟨ht.le,hb⟩,hull_le hu,hU⟩,rfl⟩
    rintro (rfl|⟨⟨t,U⟩,⟨⟨ht,hb⟩,hu,hU⟩,rfl⟩)
    · exact ⟨(tested _ _).zero_mem,by simpa⟩
    change t • U ∈ tested β L ∧ (t • U).trace.re ≤ M
    change U.trace = 1 at hU
    exact ⟨PointedCone.smul_mem _ ht hu,by
      rw [trace_smul,hU,Complex.real_smul,mul_one,Complex.ofReal_re]; exact hb⟩
  rw [he]
  exact ((isCompact_Icc.prod (compact_slice q L)).image
    (show Continuous f by unfold f; fun_prop)).insert _

theorem minimum_mass (q : ι) {G : Mat ι} (hg : Makes β L G) :
    ∃ X ∈ tested β L, Werner X ∧ Y X = G ∧
      ∀ T ∈ tested β L, Y T = G → X.trace.re ≤ T.trace.re := by
  obtain ⟨U,hu,hU⟩ := hg
  have hn : 0 ≤ U.trace.re := (norm_nonneg _).trans (norm_le_trace (tested_positive hu))
  let K := bounded β L U.trace.re ∩ {X : Operator ι β | Y X = G}
  have hc : IsCompact K := (compact_bounded q hn).inter_right
    (isClosed_eq (Ymap ι β).continuous_of_finiteDimensional continuous_const)
  have hne : K.Nonempty := ⟨U,⟨hu,le_rfl⟩,hU⟩
  obtain ⟨X,⟨⟨hx,hb⟩,hY⟩,hm⟩ := hc.exists_isMinOn hne
    (realTrace (Word ι β)).continuous_of_finiteDimensional.continuousOn
  refine ⟨_,twirl_tested hx,invariant _,(twirl_Y X).trans hY,?_⟩
  intro T hT ht
  rw [twirl_trace]
  rcases le_total T.trace.re U.trace.re with h|h
  · exact hm (show T ∈ K from ⟨⟨hT,h⟩,ht⟩)
  exact hb.trans h

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {w : ι → J} {a : ℕ}

theorem attained (q : ι) (ho : MassOrder β L w a) :
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      ∃ X ∈ tested β L, Werner X ∧ Y X = correctedGram w ε ∧
        (∀ T ∈ tested β L, Y T = correctedGram w ε → X.trace.re ≤ T.trace.re) ∧
        l ≤ X.trace.re * ε^a ∧ X.trace.re * ε^a ≤ h := by
  obtain ⟨l,h,hl,hh,H⟩ := ho
  refine ⟨l,h,hl,hh,fun ε he => ?_⟩
  obtain ⟨hlo,U,hU,_,hu,hb⟩ := H ε he
  obtain ⟨X,hX,hw,hx,hmin⟩ := minimum_mass q (L:=L) (G:=correctedGram w ε)
    (β:=β) ⟨U,hU,hu⟩
  exact ⟨X,hX,hw,hx,hmin,hlo X hX hx,
    (mul_le_mul_of_nonneg_right (hmin U hU hu) (pow_nonneg he.1.le _)).trans hb⟩

end WBBoundary.Attainment
