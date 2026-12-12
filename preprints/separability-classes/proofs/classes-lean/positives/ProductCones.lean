import Products

/-!
# Products and their cones

The unnormalized cones use exactly the amplitude factorization of
`PartitionClasses.BlockProduct`. Local multiplication preserves each
factorization, including when a block consists of a single site.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} [Fintype α] {d : α → ℕ} {P : Setoid α} {x : Word d → ℂ}

/-- The cone for an individual partition. -/
def fixed (d : α → ℕ) (P : Setoid α) : PointedCone ℝ (Operator (Word d)) :=
  PointedCone.hull ℝ {X | ∃ x : Word d → ℂ, BlockProduct P x ∧ projector x = X}

/-- The unnormalized cone attached to an ideal. -/
def mixed (d : α → ℕ) (H : Downset (Setoid α)) : PointedCone ℝ (Operator (Word d)) :=
  PointedCone.hull ℝ {X | ∃ P ∈ H.val, ∃ x : Word d → ℂ, BlockProduct P x ∧ projector x = X}

variable {H L : Downset (Setoid α)}

theorem fixed_mem (hx : BlockProduct P x) : projector x ∈ fixed d P :=
  PointedCone.subset_hull ⟨x, hx, rfl⟩

theorem mixed_mem (hp : P ∈ H.val) (hx : BlockProduct P x) : projector x ∈ mixed d H :=
  PointedCone.subset_hull ⟨P, hp, x, hx, rfl⟩

theorem fixed_le_mixed (hp : P ∈ H.val) : fixed d P ≤ mixed d H := by
  apply Submodule.span_le.mpr
  rintro X ⟨v, hv, rfl⟩
  exact mixed_mem hp hv

theorem mixed_mono (h : H ≤ L) : mixed d H ≤ mixed d L := by
  apply Submodule.span_le.mpr
  rintro X ⟨P, hp, v, hv, rfl⟩
  exact mixed_mem ((LowerSet.coe_subset_coe.mpr (show H.val ≤ L.val from h)) hp) hv

theorem local_factor (hx : BlockProduct P x) (b : Quotient P) (f : Word d → ℂ)
    (hf : ∀ u v, (∀ i, Quotient.mk P i = b → u i = v i) → f u = f v) :
    BlockProduct P (fun w => f w * x w) := by
  classical
  obtain ⟨a, ha, he⟩ := hx
  refine ⟨fun c w => (if b = c then f w else 1) * a c w, ?_, ?_⟩
  · intro c u v huv
    dsimp only
    rw [ha c u v huv]
    by_cases hb : b = c
    · subst c
      rw [hf u v huv]
    · simp [hb]
  · intro u
    dsimp only
    rw [prod_mul_distrib, Fintype.prod_ite_eq, he u]

theorem site_factor (hx : BlockProduct P x) (i : α) (f : Fin (d i) → ℂ) :
    BlockProduct P (fun w => f (w i) * x w) :=
  local_factor hx (Quotient.mk P i) (fun w => f (w i))
    (fun _ _ h => congrArg f (h i rfl))

theorem scalar_factor [Nonempty α] (hx : BlockProduct P x) (c : ℂ) :
    BlockProduct P (c • x) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact site_factor hx i (fun _ => c)

/-- Factor an indicator by independent tests on the blocks. -/
theorem product_indicator (P : Setoid α) (S : Word d → Prop) [DecidablePred S]
    (test : Quotient P → Word d → Prop)
    (locality : ∀ b u v, (∀ i, Quotient.mk P i = b → u i = v i) →
      (test b u ↔ test b v))
    (spec : ∀ u, S u ↔ ∀ b, test b u) :
    BlockProduct P (fun u => if S u then 1 else 0) := by
  classical
  refine ⟨fun b u => if test b u then 1 else 0, ?_, ?_⟩
  · intro b u v h
    simp only [locality b u v h]
  · intro u
    rw [Fintype.prod_ite_zero, prod_const_one]
    simp only [spec u]

variable [DecidableEq α]

omit [DecidableEq α] in
theorem basis_product (P : Setoid α) (w : Word d) :
    BlockProduct P (Pi.single w 1) := by
  simp only [show (Pi.single w 1 : Word d → ℂ) =
    (fun u => if u = w then 1 else 0) from funext fun u => Pi.single_apply w 1 u]
  apply product_indicator P (fun u => u = w)
    (fun b u => ∀ i, Quotient.mk P i = b → u i = w i)
  · intro b u v huv
    exact ⟨fun hu i hi => (huv i hi).symm.trans (hu i hi),
      fun hv i hi => (huv i hi).trans (hv i hi)⟩
  · intro u
    exact ⟨fun h _ i _ => congrFun h i, fun h => funext fun i => h _ i rfl⟩

theorem diagonal_of_basis (z : Word d → ℝ) :
    diagonal (fun w => (z w : ℂ)) =
      ∑ w, z w • projector (Pi.single w 1 : Word d → ℂ) := by
  ext u v
  simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, projector_entry, Pi.single_apply]
  rw [Fintype.sum_eq_single u (fun w hw => by simp [Ne.symm hw])]
  by_cases h : u = v
  · subst v
    simp [Complex.real_smul]
  · simp [h, Ne.symm h]

theorem diagonal_fixed (P : Setoid α) (z : Word d → ℝ) (hz : ∀ w, 0 ≤ z w) :
    diagonal (fun w => (z w : ℂ)) ∈ fixed d P := by
  rw [diagonal_of_basis]
  exact Submodule.sum_mem _ fun w _ =>
    PointedCone.smul_mem _ (hz w) (fixed_mem (basis_product P w))

theorem diagonal_mixed (H : Downset (Setoid α)) (z : Word d → ℝ) (hz : ∀ w, 0 ≤ z w) :
    diagonal (fun w => (z w : ℂ)) ∈ mixed d H := by
  obtain ⟨P, hp⟩ := H.property
  exact fixed_le_mixed hp (diagonal_fixed P z hz)

end
end PartitionClasses.Labels
