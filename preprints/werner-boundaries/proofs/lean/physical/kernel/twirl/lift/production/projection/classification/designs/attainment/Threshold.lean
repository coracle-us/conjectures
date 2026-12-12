import MetricComparison

/-! # Least white-noise fraction and nearest trace-normalized state -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

variable {P : PointedCone ℝ (Operator ι β)}

def normalized (P : PointedCone ℝ (Operator ι β)) : Set (Operator ι β) :=
  {Y | Y ∈ P ∧ Y.trace = 1}

def Optimal (P : PointedCone ℝ (Operator ι β)) (X : Operator ι β) (z d : ℝ) : Prop :=
  z ∈ Set.Icc (0:ℝ) 1 ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, mix X (white ι β) u ∈ P ↔ z ≤ u) ∧
    (∃ Y ∈ normalized P, d = traceNorm (Y-X) ∧
      ∀ T ∈ normalized P, d ≤ traceNorm (T-X))

omit [DecidableEq β] [Nonempty β] in
theorem mix_trace {W : Operator ι β} (hx : X.trace = 1) (hw : W.trace = 1) (u : ℝ) :
    (mix X W u).trace = 1 := by
  rw [mix,trace_add,trace_smul,trace_smul,hx,hw,← add_smul,sub_add_cancel,one_smul]

theorem optimal_exists (hP : IsCompact (normalized P)) (hw : white ι β ∈ P)
    (hx : X.trace = 1) : ∃ z d : ℝ, Optimal P X z d := by
  let f := fun u => mix X (white ι β) u
  have hf : Continuous f := by unfold f mix; fun_prop
  have hw' : white ι β ∈ normalized P := ⟨hw,white_trace ι β⟩
  have hne : (Set.Icc 0 1 ∩ f ⁻¹' normalized P).Nonempty :=
    ⟨1,⟨zero_le_one,le_rfl⟩,by simpa [f,mix] using hw'⟩
  obtain ⟨z,hz,hle⟩ := (isCompact_Icc.inter_right (hP.isClosed.preimage hf)).exists_isLeast hne
  let g := fun Y => traceNorm (Y-X)
  have hg : Continuous g := continuous_traceNorm.comp (continuous_id.sub continuous_const)
  obtain ⟨Y,hY,hmin⟩ := hP.exists_isMinOn ⟨_,hw'⟩ hg.continuousOn
  refine ⟨z,g Y,hz.1,?_,Y,hY,rfl,fun _ ht => hmin ht⟩
  intro u hu
  exact ⟨fun hm => hle ⟨hu,hm,mix_trace hx (white_trace _ _) _⟩,
    fun h => mix_monotone hw hz.2.1 h hu.2⟩

omit [Nonempty β] in
theorem optimal_zero (hw : white ι β ∈ P) (hx : X ∈ P) (ht : X.trace = 1) :
    Optimal P X 0 0 := by
  refine ⟨⟨le_rfl,zero_le_one⟩,?_,X,⟨hx,ht⟩,by rw [sub_self,traceNorm_zero],
    fun _ _ => traceNorm_nonneg _⟩
  intro u hu
  exact ⟨fun _ => hu.1,fun _ => P.add_mem
    (PointedCone.smul_mem _ (sub_nonneg.mpr hu.2) hx) (PointedCone.smul_mem _ hu.1 hw)⟩

omit [DecidableEq β] [Nonempty β] in
theorem intersection_compact {η : Type} (i : η) (q : ι) (L : η → Set (Setoid ι)) :
    IsCompact (normalized (⨅ j, tested β (L j))) := by
  have he : normalized (⨅ j, tested β (L j)) = ⋂ j, slice β (L j) := by
    ext Y
    simp only [normalized,slice,Set.mem_ofPred_eq,Set.mem_iInter,Submodule.mem_iInf]
    exact ⟨fun h j => ⟨h.1 j,h.2⟩,fun h => ⟨fun j => (h j).1,(h i).2⟩⟩
  rw [he]
  exact (compact_slice q (L i)).of_isClosed_subset
    (isClosed_iInter (fun _ => (compact_slice q _).isClosed)) (Set.iInter_subset _ i)

end WBBoundary.Attainment
