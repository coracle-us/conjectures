import FourierPair

/-!
# Tensor products of the polarization list

The independent choices at different sites factor all the relevant
finite sums. Each vector is a product on every partition.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels.Polar
noncomputable section
open Finset

abbrev Phases (α : Type) := α → Fin 4

variable {α : Type} [Fintype α] {d : α → ℕ}

def character (z : Phases α) := ∏ k, root (z k)

def vector (u v : Word d) (z : Phases α) (w : Word d) : ℂ :=
  ∏ k, ket (u k) (v k) (z k) (w k)

def scale (α : Type) [Fintype α] : ℝ := 4 ^ Fintype.card α

def mass (d : α → ℕ) : ℝ := ∏ k, (8 * (d k:ℝ))

theorem character_norm (z : Phases α) : ‖character z‖ = 1 := by
  simp [character, norm_prod, root_norm]

theorem scale_pos (α : Type) [Fintype α] : 0 < scale α := by
  unfold scale
  positivity

theorem mass_pos (hd : ∀ k, 0 < d k) : 0 < mass d :=
  prod_pos fun k _ => mul_pos (by norm_num) (by exact_mod_cast hd k)

theorem vector_product (P : Setoid α) (u v : Word d) (z : Phases α) :
    BlockProduct P (vector u v z) := by
  classical
  suffices h : ∀ s : Finset α, BlockProduct P
      (fun w : Word d => ∏ k ∈ s, ket (u k) (v k) (z k) (w k)) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 1, fun _ _ _ _ => rfl, fun w => by simp⟩
  | @insert k s hk ih =>
    simp only [prod_insert hk]
    exact site_factor ih k (ket (u k) (v k) (z k))

theorem tensor_entry (u v i j : Word d) (z : Phases α) :
    projector (vector u v z) i j = ∏ k, entry (u k) (v k) (z k) (i k) (j k) := by
  simp only [projector_entry, vector, entry, Complex.star_def, map_prod, prod_mul_distrib]

variable [DecidableEq α]

theorem tensor_extract (u v i j : Word d) :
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

theorem tensor_total (i j : Word d) :
    (∑ u : Word d, ∑ v : Word d, ∑ z, projector (vector u v z) i j) =
      if i = j then (mass d:ℂ) else 0 := by
  let f := fun k a b t => entry a b t (i k) (j k)
  have he : (∑ u : Word d, ∑ v : Word d, ∑ z, projector (vector u v z) i j) =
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
end PartitionClasses.Labels.Polar
