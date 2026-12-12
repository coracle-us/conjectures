import PlusFour.Match
/-!
# Generating pairs of row partitions

Each row carries five slots indexed by 0,1,2,3,4. Slot 1 is the fixed
identity. Slot 0 stands for a supported permutation. The other three
slots are disjoint derangements.
-/
set_option autoImplicit false
namespace PlusFour
open Finset Equiv AlonTarsiOrders WeightedPermanent
open scoped Nat

variable {N : ℕ}
abbrev star : Fin 5 := 1
abbrev Part := SetPartition 5
abbrev Pair := Part × Part

lemma B_five (N : ℕ) :
    B 3 N = ∑ π : Fin 5 → Perm (Fin N),
      (∏ v, if RowCond (fun i => π i v) then (1:ℤ) else 0) *
        (if π star = 1 then ∏ i, sgnW (π i) else 0) := by
  rw [B, ← (Fin.consEquiv fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type,
    ← (Fin.consEquiv (n := 4) fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun π _ => ?_
  rw [← (Fin.consEquiv (n := 3) fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type,
    sum_eq_single (1 : Perm (Fin N))]
  · refine sum_congr rfl fun σ _ => ?_
    have h : ∀ v : Fin N, insertId v
        (fun i => (Fin.cons π σ : Fin 4 → Perm (Fin N)) i v) =
        (fun i => (Fin.cons π (Fin.cons 1 σ) : Fin 5 → Perm (Fin N)) i v) := by
      intro v
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j =>
        induction j using Fin.cases with
        | zero => rfl
        | succ t => simp [insertId]
    change (∏ v, if RowCond (insertId v
      (fun i => (Fin.cons π σ : Fin 4 → Perm (Fin N)) i v)) then (1:ℤ) else 0) *
        (∏ i, sgnW ((Fin.cons π σ : Fin 4 → Perm (Fin N)) i)) =
      (∏ v, if RowCond (fun i => (Fin.cons π (Fin.cons 1 σ) : Fin 5 → Perm (Fin N)) i v)
        then (1:ℤ) else 0) *
      (if (1 : Perm (Fin N)) = 1 then
        ∏ i, sgnW ((Fin.cons π (Fin.cons 1 σ) : Fin 5 → Perm (Fin N)) i) else 0)
    simp only [h, ite_true, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp [sgnW]
  · intro ρ _ hρ
    apply sum_eq_zero
    intro σ _
    rw [ite_eq_right, mul_zero]
    exact hρ
  · intro h; exact (h (mem_univ _)).elim

theorem B_signed (N : ℕ) :
    B 3 N = ∑ τ : Fin N → Part, (∏ v, rowWeight (τ v)) * signedFibre star τ := by
  rw [B_five]
  simp only [rowCond_eq_sum, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [signedFibre, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_ite_zero]
  by_cases h : CompatTuple τ π
  · rw [ite_eq_left (fun v _ => h v)]
    simp only [h, true_and]
  · rw [ite_eq_right (fun h' => h fun v => h' v (mem_univ v)), zero_mul]
    simp [h]

open Classical in
noncomputable def pairTerm (O : BlockOrder 5) (w : Fin N → Pair) : ℤ :=
  let τ := fun v => (w v).1
  let σ := fun v => (w v).2
  if Good star τ ∧ ∀ v, agree star (τ v) (σ v) then
    (∏ v, rowWeight (τ v)) * (reorder star O τ * reorder star O σ * (matchCount star τ σ : ℤ))
  else 0

/-- The signed count B as an ordinary sum over the local pair types. -/
theorem B_pairs (N : ℕ) (O : BlockOrder 5) :
    B 3 N = ∑ w : Fin N → Pair, pairTerm O w := by
  let e : (Fin N → Pair) ≃ (Fin N → Part) × (Fin N → Part) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [B_signed, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun τ _ => ?_
  rw [fibre_formula star O, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_ite, mul_zero]
  rfl

end PlusFour
