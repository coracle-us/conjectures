import ProductCones

/-!
# Color words and coherent block amplitudes

A partition acts on a word through the kernel of its coloring.
The block test below accepts one common allowed color on each block.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

abbrev Ideal (α : Type) := Downset (Setoid α)
abbrev uniform (α : Type) (q : ℕ) : α → ℕ := fun _ => q
abbrev Color (α : Type) (q : ℕ) := α → Fin q
abbrev Space (α : Type) (q : ℕ) := Operator (Color α q)

def mark (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem mark_of {p : Prop} (hp : p) : mark p = 1 := if_pos hp
theorem mark_not {p : Prop} (hp : ¬p) : mark p = 0 := if_neg hp
theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> simp
theorem mark_le_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> simp

theorem mark_mono {p q : Prop} (hp : p → q) : mark p ≤ mark q := by
  by_cases h : p
  · rw [mark_of h, mark_of (hp h)]
  · rw [mark_not h]
    exact mark_nonneg q

variable {α : Type} {q : ℕ}

def Proper (H : Ideal α) := (⊤ : Setoid α) ∉ H.val

theorem outside {H : Ideal α} {P Q : Setoid α}
    (hp : P ∉ H.val) (hle : P ≤ Q) : Q ∉ H.val :=
  fun hq => hp (H.val.lower hle hq)

def monoColor (w : Color α q) := ∀ i j, w i = w j

def solid (α : Type) (a : Fin q) : Color α q := fun _ => a

theorem solid_mono (α : Type) (a : Fin q) : monoColor (solid α a) := fun _ _ => rfl

theorem solid_injective [Nonempty α] :
    Function.Injective (solid (q := q) α) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact fun _ _ h => congrFun h i

theorem mono_iff (w : Color α q) : monoColor w ↔ Setoid.ker w = ⊤ :=
  by rw [Setoid.eq_top_iff]; rfl

theorem Proper.mono_outside {H : Ideal α} (h : Proper H)
    {w : Color α q} (hw : monoColor w) : Setoid.ker w ∉ H.val := by
  rw [(mono_iff w).mp hw]
  exact h

def valid (P : Setoid α) (A : Finset (Fin q)) (w : Color α q) :=
  P ≤ Setoid.ker w ∧ ∀ i, w i ∈ A

theorem valid_full (P : Setoid α) (w : Color α q) :
    valid P univ w ↔ P ≤ Setoid.ker w := by
  simp [valid]

theorem mono_full (P : Setoid α) {w : Color α q} (hw : monoColor w) :
    valid P univ w := by
  rw [valid_full, (mono_iff w).mp hw]
  exact le_top

theorem valid_solid [Nonempty α] (P : Setoid α) (A : Finset (Fin q)) (a : Fin q) :
    valid P A (solid α a) ↔ a ∈ A :=
  ⟨fun h => h.2 (Classical.arbitrary α), fun h =>
    ⟨fun _ _ _ => rfl, fun _ => h⟩⟩

def start (P : Setoid α) (A : Finset (Fin q)) : Color α q → ℂ :=
  fun u => (mark (valid P A u) : ℂ)

theorem product_start [Fintype α] (P : Setoid α) (A : Finset (Fin q)) :
    BlockProduct (d := uniform α q) P (start P A) := by
  classical
  have he : start P A = fun u => if valid P A u then 1 else 0 := by
    funext u
    simp [start, mark, apply_ite]
  rw [he]
  let test : Quotient P → Color α q → Prop :=
    fun b w => ∃ a ∈ A, ∀ i, Quotient.mk P i = b → w i = a
  apply product_indicator (d := uniform α q) P (valid P A) test
  · intro b u v huv
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨a, ha, fun i hi => (huv i hi).symm.trans (hu i hi)⟩
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, ha, fun i hi => (huv i hi).trans (hv i hi)⟩
  · intro u
    constructor
    · rintro ⟨hp, hu⟩ b
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective b
      exact ⟨u i, hu i, fun j h => hp (Quotient.eq.mp h)⟩
    · intro hb
      constructor
      · intro i j hij
        obtain ⟨a, _, ha⟩ := hb (Quotient.mk P j)
        exact (ha i (Quotient.eq.mpr hij)).trans (ha j rfl).symm
      · intro i
        obtain ⟨a, ha, he'⟩ := hb (Quotient.mk P i)
        rwa [he' i rfl]

end
end PartitionClasses.Labels
