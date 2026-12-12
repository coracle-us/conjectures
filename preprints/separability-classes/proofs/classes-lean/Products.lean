import Profiles
import Partitions

/-!
# Pure block-product projectors

A computational-basis word chooses one local index at each party. An
amplitude factors over a partition if it is a product of functions, one
per quotient class, each depending only on coordinates in that class.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α ι : Type}

abbrev Word (d : α → ℕ) := (i : α) → Fin (d i)

def projector (x : ι → ℂ) : Operator ι := vecMulVec x (star x)

theorem projector_entry (x : ι → ℂ) (i j : ι) :
    projector x i j = x i * star (x j) := rfl

theorem projector_positive [Fintype ι] (x : ι → ℂ) : (projector x).PosSemidef :=
  posSemidef_vecMulVec_self_star x

theorem projector_rank [Fintype ι] (x : ι → ℂ) : (projector x).rank ≤ 1 := by
  rw [projector,vecMulVec_eq Unit]
  exact (rank_mul_le_left _ _).trans (by simpa using (replicateCol Unit x).rank_le_card_width)

variable [Fintype α] {d : α → ℕ}

def BlockProduct (P : Setoid α) (x : Word d → ℂ) : Prop := by
  classical
  exact ∃ a : Quotient P → Word d → ℂ,
    (∀ b u v, (∀ i, Quotient.mk P i = b → u i = v i) → a b u = a b v) ∧
    ∀ u, x u = ∏ b, a b u

theorem product_top [Nonempty α] (x : Word d → ℂ) :
    BlockProduct (⊤ : Setoid α) x := by
  classical
  have he : ∀ b : Quotient (⊤ : Setoid α), ∀ i,
      Quotient.mk (⊤ : Setoid α) i = b := by
    intro b i
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective b
    exact Quotient.eq.mpr (Setoid.eq_top_iff.mp rfl i j)
  obtain ⟨i⟩ := ‹Nonempty α›
  refine ⟨fun _ => x, ?_, ?_⟩
  · intro b u v h
    exact congrArg x (funext fun j => h j (he b j))
  · intro u
    exact (Fintype.prod_eq_single (f := fun _ => x u)
      (Quotient.mk (⊤ : Setoid α) i) (fun b h => (h (he b i).symm).elim)).symm

/-- Combining any two nonzero amplitudes independently block by block
still gives a nonzero amplitude. -/
theorem BlockProduct.splice {P : Setoid α} {x : Word d → ℂ} (h : BlockProduct P x)
    {u v w : Word d} (hu : x u ≠ 0) (hv : x v ≠ 0)
    (hw : ∀ b : Quotient P,
      (∀ i, Quotient.mk P i = b → w i = u i) ∨
      (∀ i, Quotient.mk P i = b → w i = v i)) : x w ≠ 0 := by
  classical
  obtain ⟨a,hdep,hprod⟩ := h
  rw [hprod,prod_ne_zero_iff] at hu hv ⊢
  intro b hb
  rcases hw b with hbu | hbv
  · rw [hdep b w u hbu]
    exact hu b hb
  · rw [hdep b w v hbv]
    exact hv b hb

variable [DecidableEq α]

def pure (d : α → ℕ) (P : Setoid α) : Set (Operator (Word d)) :=
  {A | ∃ x : Word d → ℂ, BlockProduct P x ∧ (projector x).trace = 1 ∧ projector x = A}

theorem pure_density (P : Setoid α) (A : Operator (Word d)) (h : A ∈ pure d P) :
    Density A := by
  obtain ⟨x,_,ht,rfl⟩ := h
  exact ⟨projector_positive x,ht⟩

theorem product_rank_bound {ρ : Operator (Word d)} {T : Downset (Setoid α)}
    (ht : Minimal (· ∈ profile (pure d) ρ) T) :
    (maxima T).ncard ≤ ρ.rank ^ 2 ∧ ρ.rank ^ 2 ≤ (∏ i, d i)^2 := by
  simpa only [Word,Fintype.card_pi,Fintype.card_fin] using minimal_rank_bound pure_density ht

end
end PartitionClasses
