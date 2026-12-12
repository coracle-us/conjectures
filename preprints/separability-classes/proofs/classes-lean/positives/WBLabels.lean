import WhiteNoise

/-!
# Positive construction for a single proper ideal

The three bundled results below state the exact profile, the sparse
witness certificate and the sharp thresholds. No nondegeneracy of the
palette is assumed separately. It follows from properness and the fit.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ} {H : Ideal α}

theorem atom_theorem (h : Proper H) (f : Fits H q) :
    2 ≤ q ∧ 0 < N H q ∧ (X H q).trace = (N H q : ℂ) ∧ (X H q).PosSemidef ∧
    (∀ u v, X H q u v = 0 ∨ X H q u v = 1) ∧
    (∀ P ∉ H.val, X H q ∈ fixed (uniform α q) P) ∧
    Density (rho H q) ∧
    (∀ L, L ∈ profile (pure (uniform α q)) (rho H q) ↔ ¬ L ≤ H) := by
  have hq := f.two h
  let : NeZero q := ⟨by omega⟩
  exact ⟨hq, N_positive h, X_trace h q, X_positive H q, X_binary H, fun _ hp => X_fixed hp q,
    rho_density h, rho_profile h f⟩

theorem witness_theorem (h : Proper H) (f : Fits H q) :
    (F f).PosSemidef ∧ F f * F f = F f ∧ (F f).trace = (q:ℂ) * (width H:ℂ) ∧
    (W f).IsHermitian ∧ (W f * X H q).trace = -(q:ℂ) ∧
    (W f).trace = (q:ℂ) * (gap H q:ℂ) ∧
    (∀ B ∈ mixed (uniform α q) H, 0 ≤ (W f * B).trace) ∧
    (∀ ε : ℝ, X H q + ε • (1 : Space α q) ∈ mixed (uniform α q) H →
      1 / ((q:ℝ) - 2 + width H) ≤ ε) :=
  ⟨(F_projector f).1, (F_projector f).2, F_trace f, W_hermitian f, W_X h f, W_trace f,
    fun _ hb => W_nonneg h f hb, fun _ hb => noise_lower h f hb⟩

theorem sharp_theorem (h : Proper H) (t : Tight H q) :
    (∀ ε : ℝ, X H q + ε • (1 : Space α q) ∈ mixed (uniform α q) H ↔
      1 / ((q:ℝ) - 2 + width H) ≤ ε) ∧
    (0 < critical H q ∧ critical H q < 1) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, Density (noisy H q p) ∧
      (H ∈ profile (pure (uniform α q)) (noisy H q p) ↔
       (q:ℝ)^Fintype.card α / ((q:ℝ)^Fintype.card α +
        (N H q:ℝ) * ((q:ℝ) - 2 + width H)) ≤ p)) :=
  ⟨noise_iff h t, critical_bounds h t.1, fun _ hp =>
    ⟨noisy_density h t.1 hp, white_iff h t hp⟩⟩

end
end PartitionClasses.Labels

#print axioms PartitionClasses.Labels.atom_theorem
#print axioms PartitionClasses.Labels.witness_theorem
#print axioms PartitionClasses.Labels.sharp_theorem
