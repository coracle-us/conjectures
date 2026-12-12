import Atom

/-!
# Individual separability outside the ideal

Adding a nonnegative diagonal preserves every fixed-partition cone.
The matrix Y for the full palette has all the required off-diagonal
entries, and its diagonal is dominated by that of X.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α ι : Type} {q : ℕ}

theorem add_diagonal [DecidableEq ι] (K : PointedCone ℝ (Operator ι))
    (hk : ∀ f : ι → ℝ, (∀ w, 0 ≤ f w) → diagonal (fun w => (f w : ℂ)) ∈ K)
    {A B : Operator ι} (ha : A ∈ K) (he : ∀ u v, u ≠ v → A u v = B u v)
    (hd : ∀ w, ∃ a b : ℝ, A w w = (a : ℂ) ∧ B w w = (b : ℂ) ∧ a ≤ b) : B ∈ K := by
  choose a b hA hB hle using hd
  let f := fun w => b w - a w
  have h : B = A + diagonal (fun w => (f w : ℂ)) := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [hA, hB, f]
    · simp [huv, he u v huv]
  rw [h]
  exact Submodule.add_mem K ha (hk f fun w => sub_nonneg.mpr (hle w))

variable [Fintype α] {H L : Ideal α}

theorem X_fixed {P : Setoid α} (hp : P ∉ H.val) (q : ℕ) :
    X H q ∈ fixed (uniform α q) P := by
  classical
  have h : Proper H := outside hp le_top
  refine add_diagonal _ (diagonal_fixed P) (Y_fixed P univ) ?_ ?_
  · intro u v huv
    rw [Y_full_off P huv, X_off H huv]
  · intro w
    exact ⟨_, _, Y_diag P _ w, X_diag h w, mark_mono fun hw => outside hp hw.1⟩

theorem X_mixed (h : ¬ L ≤ H) (q : ℕ) : X H q ∈ mixed (uniform α q) L := by
  obtain ⟨P, hp, hn⟩ : ∃ P ∈ L.val, P ∉ H.val := by
    by_contra! hs
    exact h (show L.val ≤ H.val from LowerSet.coe_subset_coe.mp fun _ hp => hs _ hp)
  exact fixed_le_mixed hp (X_fixed hn q)

theorem I_mixed [DecidableEq α] (H : Ideal α) (q : ℕ) :
    (1 : Space α q) ∈ mixed (uniform α q) H := by
  simpa using diagonal_mixed (d := uniform α q) H (fun _ => 1) (fun _ => zero_le_one)

end
end PartitionClasses.Labels
