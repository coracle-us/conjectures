import Socle.Corner
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}

def stack (X : Grid m) : Grid (r+m) :=
  Fin.append (fun _ => Fin.append (fun _ => 1) (fun _ => 0))
    (fun i => Fin.append (fun _ => 0) (X i))

variable {X : Grid m}
@[simp] lemma ll (i j : Fin r) :
    stack X (Fin.castAdd m i) (Fin.castAdd m j) = 1 := by simp [stack]
@[simp] lemma lr (i : Fin r) (j : Fin m) :
    stack X (Fin.castAdd m i) (Fin.natAdd r j) = 0 := by simp [stack]
@[simp] lemma rl (i : Fin m) (j : Fin r) :
    stack X (Fin.natAdd r i) (Fin.castAdd m j) = 0 := by simp [stack]
@[simp] lemma rr (i j : Fin m) :
    stack X (Fin.natAdd r i) (Fin.natAdd r j) = X i j := by simp [stack]

lemma tr_stack (X : Grid m) : tr (stack (r:=r) X) = stack (tr X) := by
  funext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp

lemma regular_stack (h : Regular r X) : Regular r (stack (r:=r) X) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [h.small]
  · intro i
    rw [Fin.sum_univ_add]
    cases i using Fin.addCases <;> simp [h.row]
  · intro j
    rw [Fin.sum_univ_add]
    cases j using Fin.addCases <;> simp [h.col]

lemma pref_stack (X : Grid m) (i : Fin m) (t : ℕ) :
    pref (stack X) (Fin.natAdd r i) t = pref X i (t-r) := by
  rw [pref,Fin.sum_univ_add,pref]
  simp only [rl,ite_self,sum_const_zero,zero_add,rr,Fin.val_natAdd]
  apply sum_congr rfl
  intro b _
  split_ifs <;> omega

lemma ordered_stack (h : Regular r X) (ho : Ordered X) : Ordered (stack (r:=r) X) := by
  intro i j hij t
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp [pref,Fin.sum_univ_add]
  · rename_i i j
    rw [pref_stack]
    by_cases htr : r ≤ t
    · have hh : pref (stack X) (Fin.castAdd m i) t = r := by
        simp [pref,Fin.sum_univ_add,fun a : Fin r => lt_of_lt_of_le a.isLt htr]
      rw [hh]
      by_cases hh : m ≤ t-r
      · rw [pref_full h j hh]
      · exact (pref_monotone X j (le_of_not_ge hh)).trans_eq (pref_full h j le_rfl)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge htr),pref_zero]
  · simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd] at hij
    omega
  · simp only [Fin.le_def,Fin.val_natAdd] at hij
    rw [pref_stack,pref_stack]
    exact ho _ _ (by omega) _

def ExistsBlock (m r : ℕ) : Prop :=
  ∃ X : Grid m, Regular r X ∧ Ordered X ∧ Ordered (tr X)

lemma Stack {a b : ℕ} (he : r+b = a) (h : ExistsBlock b r) : ExistsBlock a r := by
  subst a
  obtain ⟨Y,h,h1,h2⟩ := h
  refine ⟨stack Y,regular_stack h,ordered_stack h h1,?_⟩
  rw [tr_stack]
  exact ordered_stack h.flip h2

lemma block_exists (hr : r ≤ m) : ExistsBlock m r := by
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases hz : r = 0
    · subst r
      refine ⟨fun _ _ => 0,⟨by simp,by simp,by simp⟩,?_,?_⟩ <;> simp [Ordered,pref]
    by_cases hf : r = m
    · subst r
      refine ⟨fun _ _ => 1,⟨by simp,by simp,by simp⟩,?_,?_⟩ <;> simp [Ordered,pref]
    by_cases hs : r+r ≤ m
    · exact Stack (b:=m-r) (by omega) (ih _ (by omega) (by omega))
    have hh : ExistsBlock m (m-r) := Stack (b:=r) (by omega) (ih _ (by omega) (by omega))
    obtain ⟨Y,hy,h1,h2⟩ := hh
    refine ⟨opposite Y,?_,Ordered.opp_row hy h1,Ordered.opp_col hy h2⟩
    simpa [Nat.sub_sub_self hr] using hy.opposite

end Socle
