import BoundedLift

/-! # Reading kernels at the two successive critical dimensions -/
noncomputable section
open Equiv Finset Matrix WBDispersion WBDispersion.Permutations WBBoundary.Physical
namespace WBBoundary.Kernel
variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

theorem anti_iff (hd : Fintype.card β = Fintype.card α - 1)
    (hn : 1 ≤ Fintype.card α) (X : Operator α γ) :
    anti X = 0 ↔ ∃ A : Operator α β, readings A = readings X := by
  refine ⟨fun h => anti_lift hd.ge h,?_⟩
  rintro ⟨A,hA⟩
  have h : anti X = anti A := by rw [anti,anti,hA]
  exact h.trans (anti_zero (by omega) A)

theorem hermitian_iff (hd : Fintype.card β = Fintype.card α - 2)
    (hn : 2 ≤ Fintype.card α) {X : Operator α γ} (hx : X.IsHermitian) :
    Y X = 0 ↔ ∃ A : Operator α β, A.IsHermitian ∧ readings A = readings X := by
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  exact ⟨hermitian_lift hd.ge b hx, fun ⟨A,_,hA⟩ => (kernel_iff hd hn X).mpr ⟨A,hA⟩⟩

theorem anti_hermitian_iff (hd : Fintype.card β = Fintype.card α - 1)
    (hn : 1 ≤ Fintype.card α) {X : Operator α γ} (hx : X.IsHermitian) :
    anti X = 0 ↔ ∃ A : Operator α β, A.IsHermitian ∧ readings A = readings X := by
  rw [anti_iff hd hn]
  exact ⟨fun ⟨A,hA⟩ => ⟨sym α β A,sym_hermitian _,sym_preserves hx hA⟩,
    fun ⟨A,_,hA⟩ => ⟨A,hA⟩⟩

end WBBoundary.Kernel

#print axioms WBBoundary.Kernel.Kills.orthogonal
#print axioms WBBoundary.Kernel.kernel_iff
#print axioms WBBoundary.Kernel.hermitian_iff
#print axioms WBBoundary.Kernel.anti_hermitian_iff
#print axioms WBBoundary.Kernel.output_sum
#print axioms WBBoundary.Kernel.bounded_lift
