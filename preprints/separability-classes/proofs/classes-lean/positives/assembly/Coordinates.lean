import LocalBlocks

/-!
# Compression and extension by zero

The maps are complex-linear on the full matrix spaces. Extension uses
a coordinatewise left inverse and vanishes off the selected rectangle.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} {d e : α → ℕ}

def readBlock (c : Coord d e) : Op e →ₗ[ℂ] Op d where
  toFun B := B.submatrix (includeWord c) (includeWord c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_entry (c : Coord d e) (B : Op e) (u v : Word d) :
    readBlock c B u v = B (includeWord c u) (includeWord c v) := rfl

theorem read_one [Fintype α] (c : Coord d e) : readBlock c 1 = 1 :=
  Matrix.submatrix_one _ (includeWord_injective c)

theorem read_mixed [Fintype α] (c : Coord d e) {B : Op e} {H : Ideal α}
    (hb : B ∈ mixed e H) : readBlock c B ∈ mixed d H :=
  product_map _ (fun _ _ hx => ⟨_, pull_product hx (fun i => c i), rfl⟩) hb

variable [∀ i, NeZero (d i)]

def projectWord (c : Coord d e) : Word e → Word d :=
  fun w i => Function.invFun (c i) (w i)

theorem project_include (c : Coord d e) (u : Word d) :
    projectWord c (includeWord c u) = u :=
  funext fun i => Function.leftInverse_invFun (c i).injective (u i)

def place (c : Coord d e) : Op d →ₗ[ℂ] Op e where
  toFun B := Matrix.of fun u v =>
    (mark (u ∈ Set.range (includeWord c) ∧ v ∈ Set.range (includeWord c)) : ℂ) *
      B (projectWord c u) (projectWord c v)
  map_add' _ _ := by
    ext u v
    simp [mul_add]
  map_smul' _ _ := by
    ext u v
    simp [mul_left_comm]

theorem place_entry (c : Coord d e) (B : Op d) (u v : Word e) :
    place c B u v =
      (mark (u ∈ Set.range (includeWord c) ∧ v ∈ Set.range (includeWord c)) : ℂ) *
      B (projectWord c u) (projectWord c v) := rfl

theorem place_inside (c : Coord d e) (B : Op d) (u v : Word d) :
    place c B (includeWord c u) (includeWord c v) = B u v := by
  rw [place_entry, project_include, project_include,
    mark_of ⟨Set.mem_range_self _, Set.mem_range_self _⟩, Complex.ofReal_one, one_mul]

theorem place_outside (c : Coord d e) (B : Op d) (u v : Word e)
    (h : ¬(u ∈ Set.range (includeWord c) ∧ v ∈ Set.range (includeWord c))) :
    place c B u v = 0 := by
  rw [place_entry, mark_not h, Complex.ofReal_zero, zero_mul]

theorem read_place (c : Coord d e) (B : Op d) : readBlock c (place c B) = B :=
  Matrix.ext (place_inside c B)

theorem place_trace [Fintype α] [DecidableEq α] (c : Coord d e) (B : Op d) :
    (place c B).trace = B.trace := by
  symm
  exact Fintype.sum_of_injective _ (includeWord_injective c) (fun u => B u u)
    (fun w => place c B w w) (fun w hw => place_outside c B w w (fun h => hw h.1))
    (fun u => (place_inside c B u u).symm)

theorem place_mixed [Fintype α] (c : Coord d e) {B : Op d} {H : Ideal α}
    (hb : B ∈ mixed d H) : place c B ∈ mixed e H := by
  refine product_map _ ?_ hb
  intro P x hx
  refine ⟨_, multiply_products (range_product P c)
    (pull_product hx (fun i => Function.invFun (c i))), ?_⟩
  ext u v
  by_cases hu : u ∈ Set.range (includeWord c) <;>
    by_cases hv : v ∈ Set.range (includeWord c) <;>
    simp [place_entry, projector_entry, mark, hu, hv]
  rfl

end
end PartitionClasses.Labels
