import Pencils.Model

noncomputable section
open scoped RealInnerProductSpace
open Module (finrank)
namespace Pencils

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]


/-- When a real skew form is zero from a hyperplane into its domain it is zero. -/
theorem one_more {W D : Submodule ℝ H} (hw : W ≤ D)
    (hr : finrank ℝ D ≤ finrank ℝ W + 1) (T B : Module.End ℝ H)
    (hs : T.IsSymmetric)
    (h0 : ∀ x ∈ W, ∀ y ∈ D, ⟪T (B x),y⟫ = ⟪T x,B y⟫) :
    ∀ x ∈ D, ∀ y ∈ D, ⟪T (B x),y⟫ = ⟪T x,B y⟫ := by
  intro x hx y hy
  by_cases h : x ∈ W
  · exact h0 x h y hy
  have eq : W ⊔ Submodule.span ℝ {x} = D := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le hw (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    · rwa [Submodule.finrank_sup_span_singleton h]
  rw [← eq] at hy
  obtain ⟨w, hw', z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hwx : ⟪T (B x),w⟫ = ⟪T x,B w⟫ := by
    rw [hs, real_inner_comm (T w), ← h0 w hw' x hx, hs, real_inner_comm (T x)]
  have hxx : ⟪T (B x),x⟫ = ⟪T x,B x⟫ := by
    rw [hs, real_inner_comm (T x)]
  rw [map_add, map_smul, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hwx, hxx]

/-- A polynomial filter of a symmetric operator. -/
inductive FilterOf (A : Module.End ℝ H) : Module.End ℝ H → Prop
  | one : FilterOf A 1
  | suc {T : Module.End ℝ H} : FilterOf A T → FilterOf A (T*A)
  | sub {S T : Module.End ℝ H} : FilterOf A S → FilterOf A T → FilterOf A (S-T)
  | scale (c : ℝ) {T : Module.End ℝ H} : FilterOf A T → FilterOf A (c • T)

omit [FiniteDimensional ℝ H] in
theorem FilterOf.comm {A T : Module.End ℝ H} (h : FilterOf A T) :
    Commute T A := by
  induction h with
  | one => exact Commute.one_left A
  | suc _ ih => exact ih.mul_left (Commute.refl A)
  | sub _ _ ih ig => exact ih.sub_left ig
  | scale _ _ ih => exact ih.smul_left _

omit [FiniteDimensional ℝ H] in
theorem FilterOf.symm {A T : Module.End ℝ H} (h : FilterOf A T) (ha : A.IsSymmetric) :
    T.IsSymmetric := by
  induction h with
  | one => exact LinearMap.IsSymmetric.id
  | suc h ih => exact ih.mul_of_commute ha h.comm
  | sub _ _ ih ig => exact ih.sub ig
  | scale _ _ ih => exact ih.smul (by simp)

/-- A one-dimensional quotient suffices, even if the shifts do not commute. -/
theorem FilterOf.preserve {A T : Module.End ℝ H} (h : FilterOf A T)
    {W D : Submodule ℝ H} (B : Module.End ℝ H) (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hw : W ≤ D) (hr : finrank ℝ D ≤ finrank ℝ W + 1)
    (hi : ∀ x ∈ W, A x ∈ D) (hc : ∀ x ∈ W, A (B x) = B (A x)) :
    ∀ x ∈ D, ∀ y ∈ D, ⟪T (B x),y⟫ = ⟪T x,B y⟫ := by
  induction h with
  | one => exact fun x _ y _ => hb x y
  | suc h ih =>
    apply one_more hw hr _ _ ((FilterOf.suc h).symm ha)
    intro x hx y hy
    rw [Module.End.mul_apply, hc x hx, Module.End.mul_apply]
    exact ih (A x) (hi x hx) y hy
  | sub _ _ ih ig =>
    intro x hx y hy
    simp only [LinearMap.sub_apply, inner_sub_left, ih x hx y hy, ig x hx y hy]
  | scale _ _ ih =>
    intro x hx y hy
    simp only [LinearMap.smul_apply, real_inner_smul_left, ih x hx y hy]

end Pencils
