import PhaseAction

/-!
# Product decomposition for the coherent matrix

Iterating a pairwise phase test over a finite set of keys gives an
explicit product decomposition. The final matrix is described by its
diagonal support and the coherent pairs of allowed constant words.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} {q : ℕ}

def masked (P : Setoid α) (A : Finset (Fin q)) (S : Finset (Key α q)) : Space α q :=
  Matrix.of fun u v => (mark (valid P A u ∧ valid P A v ∧ ∀ k ∈ S, agrees k u v) : ℂ)

def Y (P : Setoid α) (A : Finset (Fin q)) : Space α q :=
  Matrix.of fun u v => (mark (valid P A u ∧ valid P A v ∧
    (u = v ∨ monoColor u ∧ monoColor v)) : ℂ)

theorem masked_empty (P : Setoid α) (A : Finset (Fin q)) :
    masked P A ∅ = projector (start P A) := by
  ext u v
  by_cases hu : valid P A u <;> by_cases hv : valid P A v <;>
    simp [masked, start, projector_entry, mark, hu, hv]

theorem masked_insert [DecidableEq α] (P : Setoid α) (A : Finset (Fin q))
    (S : Finset (Key α q)) (k : Key α q) :
    masked P A (insert k S) = average k (masked P A S) := by
  ext u v
  rw [average_entry]
  simp only [masked, Matrix.of_apply]
  rw [Finset.forall_mem_insert k S (fun j => agrees j u v)]
  by_cases h : agrees k u v
  · rw [if_pos h]
    simp only [h, true_and]
  · rw [if_neg h, mark_not (fun h' => h h'.2.2.1), Complex.ofReal_zero]

theorem masked_full [Fintype α] (P : Setoid α) (A : Finset (Fin q)) :
    masked P A univ = Y P A := by
  ext u v
  simp only [masked, Y, Matrix.of_apply, mem_univ, true_implies, agrees_all]

theorem Y_fixed [Fintype α] (P : Setoid α) (A : Finset (Fin q)) :
    Y P A ∈ fixed (uniform α q) P := by
  classical
  suffices h : ∀ S : Finset (Key α q), masked P A S ∈ fixed (uniform α q) P by
    rw [← masked_full]
    exact h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [masked_empty]
    exact fixed_mem (product_start P A)
  | @insert k S _ ih =>
    rw [masked_insert]
    exact average_fixed ih k

theorem Y_diag (P : Setoid α) (A : Finset (Fin q)) (w : Color α q) :
    Y P A w w = (mark (valid P A w) : ℂ) := by
  simp [Y]

theorem Y_off (P : Setoid α) (A : Finset (Fin q)) {u v : Color α q} (hne : u ≠ v) :
    Y P A u v = (mark (valid P A u ∧ valid P A v ∧ monoColor u ∧ monoColor v) : ℂ) := by
  simp [Y, hne]

theorem Y_full_off (P : Setoid α) {u v : Color α q} (hne : u ≠ v) :
    Y P univ u v = (mark (monoColor u ∧ monoColor v) : ℂ) := by
  rw [Y_off _ _ hne]
  have he : (valid P univ u ∧ valid P univ v ∧ monoColor u ∧ monoColor v) ↔
      monoColor u ∧ monoColor v :=
    ⟨fun h => h.2.2, fun h => ⟨mono_full _ h.1, mono_full _ h.2, h⟩⟩
  rw [he]

end
end PartitionClasses.Labels
