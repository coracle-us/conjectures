import ProductCones

/-!
# The trace-one section

Every nonzero product projector admits a trace-one product normalization.
The nonzero elements of a mixed cone are precisely positive multiples
of the corresponding members of the physical convex hull.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

def rays (S : Set (Operator ι)) : PointedCone ℝ (Operator ι) where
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

omit [Fintype ι] in
theorem projector_real (x : ι → ℂ) (c : ℝ) :
    projector ((c : ℂ) • x) = c^2 • projector x := by
  ext i j
  simp only [projector_entry, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  ring

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : α → ℕ}
  {H : Downset (Setoid α)} {X : Operator (Word d)}

theorem mixed_le_rays : mixed d H ≤ rays (generators (pure d) H) := by
  apply Submodule.span_le.mpr
  rintro X ⟨P, hp, x, hx, rfl⟩
  by_cases h : projector x = 0
  · exact Or.inl h
  have hps := projector_positive x
  have ht := Complex.pos_iff.mp
    (lt_of_le_of_ne hps.trace_nonneg (Ne.symm (mt hps.trace_eq_zero_iff.mp h)))
  let t := (projector x).trace.re
  have ht' : 0 < t := ht.1
  have he : (t : ℂ) = (projector x).trace := Complex.ext rfl ht.2
  let y : Word d → ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x
  have hy : projector y = t⁻¹ • projector x := by
    rw [show projector y = _ from projector_real x (Real.sqrt t)⁻¹, inv_pow, Real.sq_sqrt ht'.le]
  have ty : (projector y).trace = 1 := by
    rw [hy, trace_smul, ← he, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast ht'.ne'
  refine Or.inr ⟨t, ht', projector y, subset_convexHull ℝ _
    ⟨P, hp, y, scalar_factor hx _, ty, rfl⟩, ty, ?_⟩
  rw [hy, smul_inv_smul₀ ht'.ne']

omit [Nonempty α] in
theorem profile_mixed (h : H ∈ profile (pure d) X) : X ∈ mixed d H := by
  refine convexHull_min ?_ (PointedCone.convex (mixed d H)) h
  rintro Y ⟨P, hp, v, hv, _, rfl⟩
  exact mixed_mem hp hv

theorem profile_iff_mixed (ht : X.trace = 1) :
    H ∈ profile (pure d) X ↔ X ∈ mixed d H := by
  refine ⟨profile_mixed, fun h => ?_⟩
  rcases mixed_le_rays h with rfl | ⟨t, _, Y, hy, ty, rfl⟩
  · simp at ht
  rw [trace_smul, ty, Complex.real_smul, mul_one] at ht
  have ht' : t = 1 := by exact_mod_cast ht
  rw [ht', one_smul]
  exact hy

theorem normalized_profile {t : ℝ} (ht : 0 < t) (hx : X.trace = (t : ℂ)) :
    H ∈ profile (pure d) (t⁻¹ • X) ↔ X ∈ mixed d H := by
  rw [profile_iff_mixed, PointedCone.smul_mem_iff _ (inv_pos.mpr ht)]
  rw [trace_smul, hx, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
  exact_mod_cast ht.ne'

end
end PartitionClasses.Labels
