import PhaseRule

/-!
# The selector preserves the fixed-partition cone

The local action multiplies the chosen sites by opposite phases.
Each sign of this action is a site factor, so the two sites may
belong to different blocks, to one block, or even coincide.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix
open scoped ComplexConjugate

variable {α : Type} {q : ℕ}

def action (k : Key α q) (z : ℂ) : Space α q →ₗ[ℝ] Space α q where
  toFun X := Matrix.of (fun u v => phase k z u * conj (phase k z v) * X u v)
  map_add' X Y := by
    ext u v
    simp [mul_add]
  map_smul' a X := by
    ext u v
    simp [Complex.real_smul]
    ring

theorem action_projector (k : Key α q) (z : ℂ) (x : Color α q → ℂ) :
    action k z (projector x) = projector (fun w => phase k z w * x w) := by
  ext u v
  change phase k z u * conj (phase k z v) * projector x u v = _
  simp only [projector_entry, Complex.star_def, map_mul]
  ring

def average (k : Key α q) (X : Space α q) : Space α q :=
  (1/4 : ℝ) • (action k 1 X + action k (-1) X +
    action k Complex.I X + action k (-Complex.I) X)

instance agreesDec (k : Key α q) (u v : Color α q) : Decidable (agrees k u v) := by
  unfold agrees
  infer_instance

theorem average_entry (k : Key α q) (X : Space α q) (u v : Color α q)
    :
    average k X u v = if agrees k u v then X u v else 0 := by
  let f : ℂ → ℂ := fun z => phase k z u * conj (phase k z v)
  have he : f 1 + f (-1) + f Complex.I + f (-Complex.I) =
      if agrees k u v then 4 else 0 := by
    exact
      (selector (decide (u k.1 = k.2.2)) (decide (u k.2.1 = k.2.2))
        (decide (v k.1 = k.2.2)) (decide (v k.2.1 = k.2.2)))
  change (1/4 : ℝ) • (f 1 * X u v + f (-1) * X u v +
    f Complex.I * X u v + f (-Complex.I) * X u v) = _
  rw [← add_mul, ← add_mul, ← add_mul, he, Complex.real_smul]
  split <;> norm_num
  ring

variable [Fintype α] {P : Setoid α}

theorem phase_product {x : Color α q → ℂ}
    (h : BlockProduct (d := uniform α q) P x) (k : Key α q) (z : ℂ) :
    BlockProduct (d := uniform α q) P (fun w => phase k z w * x w) := by
  have hj := site_factor h k.2.1 (fun a => conj (if a = k.2.2 then z else 1))
  have hi := site_factor hj k.1 (fun a => if a = k.2.2 then z else 1)
  simpa only [phase, twist, decide_eq_true_eq, mul_assoc] using hi

theorem action_fixed {X : Space α q} (h : X ∈ fixed (uniform α q) P)
    (k : Key α q) (z : ℂ) : action k z X ∈ fixed (uniform α q) P := by
  suffices hle : fixed (uniform α q) P ≤
      PointedCone.comap (action k z) (fixed (uniform α q) P) from hle h
  apply Submodule.span_le.mpr
  rintro Y ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, PointedCone.mem_comap, action_projector]
  exact fixed_mem (phase_product hx k z)

theorem average_fixed {X : Space α q} (h : X ∈ fixed (uniform α q) P)
    (k : Key α q) : average k X ∈ fixed (uniform α q) P := by
  refine PointedCone.smul_mem _ (show (0:ℝ) ≤ 1/4 by norm_num) ?_
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (action_fixed h k _) (action_fixed h k _)) (action_fixed h k _)) (action_fixed h k _)

end
end PartitionClasses.Labels
