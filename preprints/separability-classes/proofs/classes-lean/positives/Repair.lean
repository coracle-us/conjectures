import RepairCounts
import Witness
import AtomPositive

/-!
# The explicit operator at the boundary

The repair is the sum of the coherent matrices for every maximal
partition on the full palette and for one tight partition with one
color deleted in turn. A single positive scalar normalizes the sum.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset

variable {α : Type} [Fintype α] {q : ℕ} {H : Ideal α}

def repair (σ : Peak H) (q : ℕ) : Space α q :=
  boundary H q • ((∑ τ : Peak H, Y τ.val univ) +
    ∑ a : Fin q, Y σ.val (univ.erase a))

theorem repair_mixed (h : Proper H) (f : Fits H q) (σ : Peak H) :
    repair σ q ∈ mixed (uniform α q) H := by
  refine PointedCone.smul_mem _ (boundary_pos h f).le (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.sum_mem _ fun τ _ =>
      fixed_le_mixed τ.property.1 (Y_fixed τ.val univ)
  · exact Submodule.sum_mem _ fun a _ =>
      fixed_le_mixed σ.property.1 (Y_fixed σ.val (univ.erase a))

theorem repair_diag (σ : Peak H) (w : Color α q) :
    repair σ q w w = ((boundary H q * (total H w + missing σ.val w) : ℝ) : ℂ) := by
  simp only [repair, Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, Matrix.sum_apply,
    Y_diag, total, missing, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum]

variable [Nonempty α]

theorem repair_budget (h : Proper H) (f : Fits H q) {σ : Peak H}
    (he : blocks σ.val = q) (w : Color α q) :
    boundary H q * (total H w + missing σ.val w) ≤
      mark (Setoid.ker w ∉ H.val) + boundary H q := by
  have hp := boundary_pos h f
  by_cases hw : Setoid.ker w ∈ H.val
  · rw [mark_not (not_not.mpr hw), forbidden_missing he hw, add_zero, zero_add]
    exact mul_le_of_le_one_right hp.le (forbidden_total hw)
  · rw [mark_of hw]
    calc
      _ ≤ boundary H q * (gap H q + 1) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        refine (add_le_add (total_le H w) (missing_le σ.val w)).trans_eq ?_
        unfold gap
        ring
      _ = _ := by rw [mul_add, boundary_mul h f, mul_one]

omit [Fintype α] in
theorem Y_deleted_pair (P : Setoid α) {a b : Fin q} (hab : a ≠ b) :
    (∑ j : Fin q, Y P (univ.erase j) (solid α a) (solid α b)) = (((q:ℝ)-2 : ℝ) : ℂ) := by
  have hn : solid α a ≠ solid α b := fun he => hab (solid_injective he)
  rw [← missing_pair hab, Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  simp [Y_off P _ hn, valid_solid, solid_mono]

theorem repair_off (h : Proper H) (f : Fits H q) (σ : Peak H)
    {u v : Color α q} (hne : u ≠ v) :
    repair σ q u v = X H q u v := by
  rw [repair, Matrix.smul_apply, Complex.real_smul, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sum_apply]
  by_cases hc : monoColor u ∧ monoColor v
  · obtain ⟨a, rfl⟩ := (solid_range u).mpr hc.1
    obtain ⟨b, rfl⟩ := (solid_range v).mpr hc.2
    have hab : a ≠ b := fun he => hne (congrArg _ he)
    have hy (τ : Peak H) : Y τ.val univ (solid α a) (solid α b) = 1 := by
      rw [Y_full_off _ hne, mark_of hc, Complex.ofReal_one]
    simp only [hy, sum_const, card_univ, peak_card, nsmul_eq_mul, mul_one,
      Y_deleted_pair σ.val hab, X_solid]
    have hg : (width H : ℂ) + (((q:ℝ)-2 : ℝ) : ℂ) = (gap H q : ℂ) := by
      simp [gap, add_comm]
    rw [hg, ← Complex.ofReal_mul, boundary_mul h f, Complex.ofReal_one]
  · have hy (P : Setoid α) (A : Finset (Fin q)) : Y P A u v = 0 := by
      rw [Y_off _ _ hne, mark_not (fun hv => hc hv.2.2), Complex.ofReal_zero]
    rw [X_off H hne, mark_not hc]
    simp [hy]

end
end PartitionClasses.Labels
