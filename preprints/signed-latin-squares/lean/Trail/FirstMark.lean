import Trail.Star
/-! # Marking a cycle and applying the negative-colour formula -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Trail
open Finset Equiv Polynomial AlonTarsiOrders Multidigraph
open scoped Nat

variable {n : ℕ}

def pairSign {V : Type} [Fintype V] [DecidableEq V] (P : Fin 2 → Perm V) : ℤ :=
  ∏ i, (Perm.sign (P i) : ℤ)

theorem gprime (n : ℕ) : (derivative (ladderPoly (n+1))).eval (-1) =
    ∑ S : Finset (StarArc n),
      (∑ F ∈ S.powerset, ∑ P ∈ arcPartitions F 2,
        (-1)^#F * pairSign P * eulerCircuitCount (S \ F) * white S) := by
  rw [cut_ladder,derivative_sum,eval_finsetSum]
  refine sum_congr rfl fun S _ => ?_
  simp only [derivative_mul,derivative_comp,derivative_sub,derivative_X,derivative_one,
    sub_zero,one_mul,derivative_natCast,mul_zero,add_zero,eval_mul,eval_comp,eval_sub,
    eval_X,eval_one,eval_natCast]
  rw [show (-1:ℤ)-1 = -((2:ℕ):ℤ) by norm_num,derivative_circuitPoly_eval_neg,sum_mul]
  refine sum_congr rfl fun F _ => ?_
  rw [← coeff_det_pow,coeff_det_pow_eq_sum,mul_sum,sum_mul,sum_mul]
  rfl

theorem pairs_disjoint {α : Type} [Fintype α] [DecidableEq α] (f : Finset α → Finset α → ℤ) :
    ∑ S : Finset α, ∑ F ∈ S.powerset, f F (S \ F) =
      ∑ F : Finset α, ∑ Y ∈ univ.filter (Disjoint F), f F Y := by
  rw [sum_comm' (t':=univ) (s':=fun F => univ.filter fun S => F ⊆ S) (h:=by simp)]
  refine sum_congr rfl fun F _ => ?_
  refine sum_nbij' (fun S => S \ F) (fun Y => F ∪ Y)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,disjoint_sdiff⟩)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,subset_union_left⟩)
    (fun _ h => union_sdiff_of_subset (mem_filter.mp h).2)
    (fun _ h => union_sdiff_cancel_left (mem_filter.mp h).2) (fun _ _ => rfl)

theorem arc_formula (n : ℕ) : (derivative (ladderPoly (n+1))).eval (-1) =
    ∑ P ∈ univ.filter (fun P : Fin 2 → Perm (Fin n) => IsArcDisjoint P),
      ∑ Y ∈ univ.filter (Disjoint (tupleArcs P)),
        (-1)^#(tupleArcs P) * pairSign P * eulerCircuitCount Y * white (tupleArcs P ∪ Y) := by
  let f := fun (F Y : Finset (StarArc n)) (P : Fin 2 → Perm (Fin n)) =>
    (-1)^#F * pairSign P * eulerCircuitCount Y * white (F ∪ Y)
  rw [gprime, ← sum_arcPartitions_eq_sum (fun F P => ∑ Y ∈ univ.filter (Disjoint F), f F Y P)]
  have h := pairs_disjoint (fun F Y : Finset (StarArc n) => ∑ P ∈ arcPartitions F 2, f F Y P)
  refine Eq.trans ?_ (h.trans (sum_congr rfl fun F _ => sum_comm))
  refine sum_congr rfl fun S _ => sum_congr rfl fun F hf => ?_
  simp only [f,union_sdiff_of_subset (mem_powerset.mp hf)]

end Trail
