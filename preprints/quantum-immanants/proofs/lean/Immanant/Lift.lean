import Immanant.Braid

/-! Extending a function on the sorted rows. Strict descents define
a terminating recursion. Local comparisons prove all descent equations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def weight (a : U) := 4*(a 0).val + 3*(a 1).val + 2*(a 2).val + (a 3).val

lemma lower {a : U} {i : I} (h : drop a i) : weight (flipAt a i) < weight a := by
  fin_cases i
  · change (a 1).val < (a 0).val at h
    change 4*(a 1).val + 3*(a 0).val + 2*(a 2).val + (a 3).val < _
    unfold weight
    omega
  · change (a 2).val < (a 1).val at h
    change 4*(a 0).val + 3*(a 2).val + 2*(a 1).val + (a 3).val < _
    unfold weight
    omega
  · change (a 3).val < (a 2).val at h
    change 4*(a 0).val + 3*(a 1).val + 2*(a 3).val + (a 2).val < _
    unfold weight
    omega
  · change (a 4).val < (a 3).val at h
    change 4*(a 0).val + 3*(a 1).val + 2*(a 2).val + (a 4).val < _
    unfold weight
    omega

open Classical in
def extendF (v : K) (g : U → V K) (a : U) : V K :=
  if h : ∃ i : I, drop a i then
    op v h.choose (extendF v g (flipAt a h.choose))
  else g a
termination_by weight a
decreasing_by exact lower h.choose_spec

lemma sorted_value (v : K) (g : U → V K) {a : U} (ha : Monotone a) : extendF v g a = g a := by
  have hn : ¬∃ i, drop a i := by
    rintro ⟨i,hi⟩
    exact (Fin.monotone_iff_le_succ.mp ha i).not_gt hi
  rw [extendF, dite_eq_right hn]

lemma op_smul (v t : K) (i : I) (f : V K) : op v i (t • f) = t • op v i f := by
  funext c
  simp only [op,Pi.smul_apply,smul_eq_mul]
  ring

lemma distant {i j : I} (h : i.val+1 < j.val ∨ j.val+1 < i.val) (a : U) :
    drop (flipAt a j) i ↔ drop a i := by
  obtain ⟨e1,e2,e3,e4⟩ := (by decide : ∀ i j : I, i.val+1 < j.val ∨ j.val+1 < i.val →
    i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧
    i.succ ≠ j.succ) i j h
  simp only [drop,flip_ne a j i.castSucc e1 e2,flip_ne a j i.succ e3 e4]

lemma distant_flat {i j : I} (h : i.val+1 < j.val ∨ j.val+1 < i.val) (a : U) :
    flat (flipAt a j) i ↔ flat a i := by
  obtain ⟨e1,e2,e3,e4⟩ := (by decide : ∀ i j : I, i.val+1 < j.val ∨ j.val+1 < i.val →
    i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧
    i.succ ≠ j.succ) i j h
  simp only [flat,flip_ne a j i.castSucc e1 e2,flip_ne a j i.succ e3 e4]

lemma adjacent_move {i j : I} (h : i.val+1 = j.val) (a : U) :
    flipAt a i j.castSucc = a i.castSucc ∧ flipAt a i j.succ = a j.succ ∧
    flipAt a j i.castSucc = a i.castSucc ∧ flipAt a j i.succ = a j.succ ∧
    flipAt (flipAt a i) j i.castSucc = a i.succ ∧ flipAt (flipAt a i) j i.succ = a j.succ ∧
    flipAt (flipAt a j) i j.castSucc = a i.castSucc ∧ flipAt (flipAt a j) i j.succ = a j.castSucc := by
  obtain ⟨e,e1,e2,e3⟩ := adjacent_indices h
  have ei (u : U) : flipAt u i j.castSucc = u i.castSucc := by rw [← e,flip_right]
  have ej (u : U) : flipAt u j i.succ = u j.succ := by rw [e,flip_left]
  simp only [ei,ej,flip_left,flip_right, flip_ne _ j i.castSucc e1 e2,
    flip_ne _ i j.succ e2.symm e3.symm,and_self]

end Immanant
