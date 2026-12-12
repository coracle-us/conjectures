import WBLabels

/-!
# Local coordinate maps

Reindexing an amplitude at each site preserves its block factorization.
A zero extension also needs the product of the local range indicators.
These statements hold for arbitrary finite local dimensions.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} {d e : α → ℕ}

abbrev Coord (d e : α → ℕ) := ∀ i, Fin (d i) ↪ Fin (e i)

abbrev Op (d : α → ℕ) := Operator (Word d)

def includeWord (c : Coord d e) : Word d → Word e := fun w i => c i (w i)

theorem includeWord_injective (c : Coord d e) : Function.Injective (includeWord c) :=
  fun _ _ he => funext fun i => (c i).injective (congrFun he i)

theorem includeWord_range (c : Coord d e) (w : Word e) :
    w ∈ Set.range (includeWord c) ↔ ∀ i, w i ∈ Set.range (c i) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨u i, rfl⟩
  · intro hw
    choose u hu using hw
    exact ⟨u, funext hu⟩

variable [Fintype α] {P : Setoid α}

theorem pull_product {x : Word e → ℂ} (h : BlockProduct P x)
    (f : ∀ i, Fin (d i) → Fin (e i)) :
    BlockProduct P (fun u : Word d => x (fun i => f i (u i))) := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨fun b u => a b (fun i => f i (u i)),
    fun b u v huv => ha b _ _ (fun i hi => congrArg (f i) (huv i hi)), fun _ => he _⟩

theorem multiply_products {x y : Word d → ℂ} (hx : BlockProduct P x) (hy : BlockProduct P y) :
    BlockProduct P (fun u => x u * y u) := by
  classical
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  refine ⟨fun i u => a i u * b i u, fun i u v h => congrArg₂ (· * ·) (ha i u v h)
    (hb i u v h), ?_⟩
  intro u
  dsimp only
  rw [ea, eb, prod_mul_distrib]

theorem range_product (P : Setoid α) (c : Coord d e) :
    BlockProduct P (fun w => (mark (w ∈ Set.range (includeWord c)) : ℂ)) := by
  classical
  simp only [mark, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one]
  apply product_indicator P (· ∈ Set.range (includeWord c))
    (fun b w => ∀ i, Quotient.mk P i = b → w i ∈ Set.range (c i))
  · intro b u v huv
    exact ⟨fun hu i hi => (huv i hi) ▸ hu i hi,
      fun hv i hi => (huv i hi).symm ▸ hv i hi⟩
  · intro w
    rw [includeWord_range]
    exact ⟨fun h _ i _ => h i, fun h i => h _ i rfl⟩

theorem product_map (φ : Op d →ₗ[ℂ] Op e)
    (h : ∀ (P : Setoid α) (x : Word d → ℂ), BlockProduct P x →
      ∃ y : Word e → ℂ, BlockProduct P y ∧ φ (projector x) = projector y)
    {H : Ideal α} {B : Op d} (hb : B ∈ mixed d H) :
    φ B ∈ mixed e H := by
  suffices hle : mixed d H ≤ PointedCone.comap (φ.restrictScalars ℝ) (mixed e H) from hle hb
  apply Submodule.span_le.mpr
  rintro X ⟨P, hp, x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := h P x hx
  change φ (projector x) ∈ mixed e H
  rw [he]
  exact mixed_mem hp hy

end
end PartitionClasses.Labels
