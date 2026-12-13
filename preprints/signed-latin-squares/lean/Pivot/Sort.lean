import Pivot.Value
import Pivot.Statement
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv
open PivotSheet hiding K
open scoped Nat
variable {N p d : ℕ} [NeZero N] {a : Fin 2} {z : Fin 3}


def cost (f : Fin N → Fin 5) : ℤ :=
   (∏ l, (#(univ.filter fun x => f x = l))! : ℕ)

omit [NeZero N] in
lemma mass (f : Fin N → Fin 5) :
    (∑ u : Perm (Fin N), br (Monotone (f ∘ u))) = cost f := by
  classical
  rw [← Equiv.sum_comp (Equiv.mulRight (Tuple.sort f))]
  have h (u : Perm (Fin N)) :
      Monotone (f ∘ (Equiv.mulRight (Tuple.sort f) u)) ↔ f ∘ u = f := by
    rw [← Tuple.comp_sort_eq_comp_iff_monotone]
    change (f ∘ u) ∘ (Tuple.sort f : Fin N → Fin N) = f ∘ (Tuple.sort f : Fin N → Fin N) ↔ _
    constructor
    · intro e
      funext i
      obtain ⟨j,rfl⟩ := (Tuple.sort f).surjective i
      exact congrFun e j
    · intro e
      rw [e]
  simp_rw [h]
  rw [count,DomMulAct.stabilizer_card]
  simp only [cost,Fintype.card_subtype]

lemma tag0 (i : Fin N) (f : Fin N → Fin 3) (x : Fin N) :
   tags i f x = 0 ↔ x=0 := by
  unfold tags
  split_ifs <;> simp_all

lemma must_fix (i : Fin N) (f : Fin N → Fin 3) (u : Perm (Fin N))
    (hm : Monotone (tags i f ∘ u)) : u 0=0 := by
  obtain ⟨x,hx⟩ := u.surjective 0
  have h : tags i f (u 0) ≤ tags i f (u x) := hm (Fin.zero_le _)
  rw [(tag0 ..).mpr hx] at h
  exact (tag0 ..).mp (le_antisymm h (Fin.zero_le _))

lemma fixing (m : ℕ) :
    (∑ u : Perm (Fin (m+1)), br (u 0 = 0)) = ((m)! : ℤ) := by
  rw [← Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type]
  simp [br,Fintype.card_perm]

lemma count_sorted (i : Fin N) (f : Fin N → Fin 3) :
    (∑ u : Perm (Fin N), br (u 0=0) * br (Monotone (tags i f ∘ u.symm))) = cost (tags i f) := by
  rw [← mass,← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun u _ => ?_
  change br (u.symm 0=0) * br (Monotone (tags i f ∘ u)) = _
  by_cases h : Monotone (tags i f ∘ u)
  · rw [brT (u.symm_apply_eq.mpr (must_fix i f u h).symm),one_mul]
  · rw [brF h,mul_zero]

end Pivot
