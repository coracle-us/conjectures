import ClosedProducts

/-! # The trace-one section is a compact convex hull -/
noncomputable section
open Matrix Finset Equiv WBDispersion WBDispersion.Permutations WBBoundary.Physical
  WBBoundary.Lift WBBoundary.Collective WBBoundary.Production WBBoundary.Projection
  WBBoundary.Classification WBBoundary.Explicit
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Elementwise Classical
namespace WBBoundary.Attainment
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]
  {L : Set (Setoid ι)} {π : Setoid ι} {x : Ket ι β} {X : Operator ι β}

def rays (S : Set (Operator ι β)) : PointedCone ℝ (Operator ι β) where
  carrier := {X | X = 0 ∨ ∃ t : ℝ, 0 < t ∧
    ∃ Y ∈ convexHull ℝ S, Y.trace = 1 ∧ X = t • Y}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro X Y hx hy
    rcases hx with rfl | ⟨a, ha, U, hu, tu, rfl⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨b, hb, V, hv, tv, rfl⟩
    · rw [add_zero]
      exact Or.inr ⟨a, ha, U, hu, tu, rfl⟩
    have hc := add_pos ha hb
    have hs : a / (a+b) + b / (a+b) = 1 := by
      rw [← add_div, div_self hc.ne']
    refine Or.inr ⟨a+b, hc, _, convex_convexHull ℝ S hu hv
      (div_nonneg ha.le hc.le) (div_nonneg hb.le hc.le) hs, ?_, ?_⟩
    · rw [trace_add, trace_smul, trace_smul, tu, tv, ← add_smul, hs, one_smul]
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
  smul_mem' := by
    rintro ⟨a, ha⟩ X hx
    change a • X = 0 ∨ _
    rcases ha.eq_or_lt with rfl | hp
    · exact Or.inl (zero_smul ℝ X)
    rcases hx with rfl | ⟨b, hb, Y, hy, ty, rfl⟩
    · exact Or.inl (smul_zero _)
    · exact Or.inr ⟨a*b, mul_pos hp hb, Y, hy, ty, smul_smul a b Y⟩

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem proj_real (x : Ket ι β) (c : ℝ) :
    proj ((c : ℂ) • x) = c^2 • proj x := by
  ext i j
  simp only [proj,Matrix.of_apply,PiLp.smul_apply,smul_eq_mul,map_mul,
    Complex.conj_ofReal, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  ring

omit [DecidableEq β] [Nonempty β] in
theorem tested_le (q : ι) : tested β L ≤ rays (units β L) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨π,hπ,x,hx,rfl⟩
  by_cases h : x = 0
  · exact Or.inl (by ext i j; simp [h,proj])
  have hh := norm_pos_iff.mpr h
  let y := (((‖x‖)⁻¹:ℝ):ℂ) • x
  have hy : ‖y‖ = 1 := by
    rw [show y = (((‖x‖)⁻¹:ℝ):ℂ) • x from rfl,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  refine Or.inr ⟨‖x‖^2,sq_pos_of_pos hh,proj y,subset_convexHull ℝ _
    ⟨π,hπ,y,scaled_block q _ hx,hy,rfl⟩,?_,?_⟩
  · rw [proj_trace,hy]; simp
  unfold y
  rw [proj_real,inv_pow,smul_inv_smul₀ (pow_ne_zero _ hh.ne')]

omit [DecidableEq β] [Nonempty β] in
theorem hull_le : convexHull ℝ (units β L) ⊆ tested β L := by
  apply convexHull_min _ (PointedCone.convex (tested β L))
  rintro _ ⟨π,hπ,x,hx,_,rfl⟩
  exact PointedCone.subset_hull ⟨π,hπ,x,hx,rfl⟩

omit [DecidableEq β] [Nonempty β] in
theorem hull_trace (hx : X ∈ convexHull ℝ (units β L)) : X.trace = 1 := by
  have hc : Convex ℝ {Y : Operator ι β | Y.trace = 1} := by
    intro U hu V hv a b _ _ hab
    change U.trace = 1 at hu
    change V.trace = 1 at hv
    change (a • U + b • V).trace = 1
    rw [trace_add,trace_smul,trace_smul,hu,hv,← add_smul,hab,one_smul]
  refine convexHull_min ?_ hc hx
  rintro _ ⟨π,_,x,_,hn,rfl⟩
  change (proj x).trace = 1
  simp [proj_trace,hn]

def slice (β : Type) [Fintype β] (L : Set (Setoid ι)) : Set (Operator ι β) :=
  {X | X ∈ tested β L ∧ X.trace = 1}

omit [DecidableEq β] [Nonempty β] in
theorem slice_eq (q : ι) : slice β L = convexHull ℝ (units β L) := by
  ext X
  constructor
  · rintro ⟨hx,ht⟩
    rcases tested_le q hx with rfl | ⟨t,_,Y,hy,ty,rfl⟩
    · simp at ht
    rw [trace_smul,ty,Complex.real_smul,mul_one] at ht
    have he : t = 1 := by exact_mod_cast ht
    rwa [he,one_smul]
  exact fun hx => ⟨hull_le hx,hull_trace hx⟩

omit [DecidableEq β] [Nonempty β] in
theorem compact_slice (q : ι) (L : Set (Setoid ι)) : IsCompact (slice β L) := by
  rw [slice_eq q]
  exact compact_hull (compact_units q L)

end WBBoundary.Attainment
