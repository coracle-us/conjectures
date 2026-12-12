import TraceSection
import Coherence

/-!
# The atom associated with an ideal

The matrix has a coherent all-ones block on the constant words. Each
other word contributes a unit diagonal entry exactly when its equality
partition lies outside the ideal. Thus every entry is zero or one.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {α : Type} {q : ℕ}

def coherent (α : Type) (q : ℕ) : Color α q → ℂ :=
  fun w => (mark (monoColor w) : ℂ)

def X (H : Ideal α) (q : ℕ) : Space α q :=
  Matrix.of fun u v => (mark ((u = v ∧ Setoid.ker u ∉ H.val) ∨
    (monoColor u ∧ monoColor v)) : ℂ)

def N (H : Ideal α) (q : ℕ) : ℕ :=
  {w : Color α q | Setoid.ker w ∉ H.val}.ncard

def rho (H : Ideal α) (q : ℕ) : Space α q :=
  (N H q : ℝ)⁻¹ • X H q

variable {H : Ideal α}

theorem X_binary (H : Ideal α) (u v : Color α q) : X H q u v = 0 ∨ X H q u v = 1 := by
  simp only [X, Matrix.of_apply, mark]
  split <;> simp

theorem X_diag (h : Proper H) (w : Color α q) :
    X H q w w = (mark (Setoid.ker w ∉ H.val) : ℂ) := by
  have he : ((w = w ∧ Setoid.ker w ∉ H.val) ∨ (monoColor w ∧ monoColor w)) ↔
      Setoid.ker w ∉ H.val :=
    ⟨fun hw => hw.elim And.right (fun hc => h.mono_outside hc.1), fun hw => Or.inl ⟨rfl, hw⟩⟩
  rw [X, Matrix.of_apply, he]

theorem X_solid (H : Ideal α) (a b : Fin q) : X H q (solid α a) (solid α b) = 1 := by
  simp [X, solid_mono, mark]

theorem X_off (H : Ideal α) {u v : Color α q} (hne : u ≠ v) :
    X H q u v = (mark (monoColor u ∧ monoColor v) : ℂ) := by
  simp [X, hne]

theorem coherent_entry (u v : Color α q) :
    projector (coherent α q) u v = (mark (monoColor u ∧ monoColor v) : ℂ) := by
  by_cases hu : monoColor u <;> by_cases hv : monoColor v <;>
    simp [projector_entry, coherent, mark, hu, hv]

theorem X_decomposition [Fintype α] (H : Ideal α) (q : ℕ) :
    X H q = projector (coherent α q) +
      diagonal (fun w => (mark (¬monoColor w ∧ Setoid.ker w ∉ H.val) : ℂ)) := by
  ext u v
  rw [Matrix.add_apply, diagonal_apply, coherent_entry]
  by_cases huv : u = v
  · subst v
    by_cases hu : monoColor u <;> simp [X, hu] <;> simp [mark]
  · rw [if_neg huv, add_zero, X_off H huv]

theorem X_positive [Fintype α] (H : Ideal α) (q : ℕ) : (X H q).PosSemidef := by
  classical
  rw [X_decomposition]
  exact (projector_positive _).add (PosSemidef.diagonal fun _ =>
    Complex.nonneg_iff.mpr ⟨mark_nonneg _, rfl⟩)

theorem N_positive [Finite α] [NeZero q] (h : Proper H) : 0 < N H q := by
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  exact ⟨solid α (0 : Fin q), h.mono_outside (solid_mono _ _)⟩

variable [Fintype α] [DecidableEq α]

theorem X_trace (h : Proper H) (q : ℕ) : (X H q).trace = (N H q : ℂ) := by
  classical
  simp only [trace, diag_apply, X_diag h, mark, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero]
  rw [sum_boole, N, Set.ncard_eq_toFinset_card]
  congr 2
  ext w
  simp

theorem rho_trace [NeZero q] (h : Proper H) : (rho H q).trace = 1 := by
  have hn : (N H q : ℂ) ≠ 0 := by exact_mod_cast (N_positive h (q := q)).ne'
  rw [rho, trace_smul, X_trace h, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ hn]

theorem rho_density [NeZero q] (h : Proper H) : Density (rho H q) :=
  ⟨(X_positive H q).smul (by positivity : (0:ℝ) ≤ (N H q : ℝ)⁻¹), rho_trace h⟩

theorem rho_profile_iff_mixed [Nonempty α] [NeZero q] (h : Proper H) (L : Ideal α) :
    L ∈ profile (pure (uniform α q)) (rho H q) ↔ X H q ∈ mixed (uniform α q) L := by
  have hp : (0:ℝ) < N H q := by exact_mod_cast (N_positive h (q := q))
  exact normalized_profile hp (by rw [X_trace h, Complex.ofReal_natCast])

end
end PartitionClasses.Labels
