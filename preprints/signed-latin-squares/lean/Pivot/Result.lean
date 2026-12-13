import Pivot.Strip
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


theorem field_test : FieldTest := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,ha,hh⟩ := reduction p hp h
  obtain ⟨u,hu,eu⟩ := together h 0
  obtain ⟨v,hv,ev⟩ := together h 1
  refine ⟨ha,?_⟩
  rw [←smallK_sum,hu,hv,←mul_add,
     Int.mul_ediv_cancel_left _ (pow_ne_zero 4 (show (p:ℤ) ≠ 0 by omega))] at hh
  rw [← ZMod.intCast_eq_intCast_iff] at hh ⊢
  norm_num at eu ev
  push_cast at hh ⊢
  linear_combination 216*hh + 9*eu + 4*ev

end Pivot
