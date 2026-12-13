import Immanant.Statement

/-! Normalized Hecke representations give exactly the necessary cyclicity. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

abbrev EndK (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

/-- Two identities (4.1) on generator multiplication, with zero or one correction. -/
def HeckeRule (v : K) {d : ℕ} (R : W n → EndK K d) : Prop :=
  ∀ (s t : Fin n), s.val + 1 = t.val → ∀ w : W n,
  R (Equiv.swap s t) * R w =
    R (Equiv.swap s t * w) + (if w.symm s > w.symm t then (v-v⁻¹) • R w else 0) ∧
  R w * R (Equiv.swap s t) =
    R (w * Equiv.swap s t) + (if w s > w t then (v-v⁻¹) • R w else 0)

theorem cyclic_trace {d : ℕ} {R : W n → EndK K d} (h : HeckeRule v R) :
    Cyclic v (fun w => Matrix.trace (R w)) := by
  intro s t hst w
  obtain ⟨hl,hr⟩ := h s t hst w
  have he := Matrix.trace_mul_comm (R (Equiv.swap s t)) (R w)
  rw [hl,hr,Matrix.trace_add,Matrix.trace_add] at he
  split_ifs at he ⊢ <;> simpa only [Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] using he

end Immanant
