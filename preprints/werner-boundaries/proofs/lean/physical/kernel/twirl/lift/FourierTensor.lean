import FourierPair

/-!
# Tensor products of the polarization list

The independent choices at different sites factor all the relevant
finite sums. Each vector is a product on every partition.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WBBoundary.Lift.Polar
noncomputable section
open WBDispersion WBDispersion.Permutations WBBoundary.Physical
open Finset

abbrev Phases (α : Type) := α → Fin 4

variable {α : Type} [Fintype α] {β : Type} [DecidableEq β]

def character (z : Phases α) := ∏ k, root (z k)

def vector (u v : Word α β) (z : Phases α) (w : Word α β) : ℂ :=
  ∏ k, ket (u k) (v k) (z k) (w k)

def scale (α : Type) [Fintype α] : ℝ := 4 ^ Fintype.card α

def mass (α β : Type) [Fintype α] [Fintype β] : ℝ := ∏ _ : α, (8 * (Fintype.card β:ℝ))

theorem character_norm (z : Phases α) : ‖character z‖ = 1 := by
  simp [character, norm_prod, root_norm]

theorem scale_pos (α : Type) [Fintype α] : 0 < scale α := by
  unfold scale
  positivity

theorem mass_pos (α β : Type) [Fintype α] [Fintype β] [Nonempty β] :
    0 < mass α β :=
  prod_pos fun _ _ => mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)

def projector (x : Word α β → ℂ) := proj (WithLp.toLp 2 x : Ket α β)

omit [Fintype α] [DecidableEq β] in
theorem projector_entry (x : Word α β → ℂ) (u v : Word α β) :
    projector x u v = x u * star (x v) := rfl

omit [DecidableEq β] in
theorem simple (P : Setoid α) (g : α → β → ℂ) :
    BlockProduct P (WithLp.toLp 2 (fun w => ∏ k, g k (w k)) : Ket α β) := by
  classical
  refine ⟨fun b w => ∏ k : {k // Quotient.mk P k = b}, g k.val (w k.val), ?_,?_⟩
  · intro b u v huv
    exact prod_congr rfl (fun k _ => by rw [huv k.val k.property])
  intro w
  exact (Fintype.prod_fiberwise (Quotient.mk P) (fun k => g k (w k))).symm

theorem vector_product (P : Setoid α) (u v : Word α β) (z : Phases α) :
    BlockProduct P (WithLp.toLp 2 (vector u v z) : Ket α β) :=
  simple P (fun k => ket (u k) (v k) (z k))

theorem tensor_entry (u v i j : Word α β) (z : Phases α) :
    projector (vector u v z) i j = ∏ k, entry (u k) (v k) (z k) (i k) (j k) := by
  simp only [projector_entry, vector, entry, Complex.star_def, map_prod, prod_mul_distrib]

variable [DecidableEq α]

theorem tensor_extract (u v i j : Word α β) :
    (∑ z, character z * projector (vector u v z) i j) =
      if i = u ∧ j = v then (scale α:ℂ) else 0 := by
  simp only [character, tensor_entry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun k t => root t * entry (u k) (v k) t (i k) (j k))]
  simp only [extract, Fintype.prod_ite_zero, prod_const, card_univ, scale, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  have he : (∀ k, i k = u k ∧ j k = v k) ↔ i = u ∧ j = v := by
    simp only [forall_and, funext_iff]
  simp only [he]

variable [Fintype β]

theorem tensor_total (i j : Word α β) :
    (∑ u : Word α β, ∑ v : Word α β, ∑ z, projector (vector u v z) i j) =
      if i = j then (mass α β:ℂ) else 0 := by
  let f := fun k a b t => entry a b t (i k) (j k)
  have he : (∑ u : Word α β, ∑ v : Word α β, ∑ z, projector (vector u v z) i j) =
      ∏ k, ∑ a, ∑ b, ∑ t, f k a b t := by
    rw [Fintype.prod_sum (fun k a => ∑ b, ∑ t, f k a b t)]
    apply sum_congr rfl
    intro u _
    rw [Fintype.prod_sum (fun k b => ∑ t, f k (u k) b t)]
    apply sum_congr rfl
    intro v _
    rw [Fintype.prod_sum (fun k t => f k (u k) (v k) t)]
    exact sum_congr rfl fun z _ => tensor_entry _ _ _ _ z
  rw [he]
  simp only [f, total, Fintype.prod_ite_zero, mass, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, ← funext_iff]

end
end WBBoundary.Lift.Polar
