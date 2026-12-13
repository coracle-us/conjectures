import Immanant.Fibre

/-! Select the sole relevant term of α₄ α₁ − α₅ and move its rows into order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


def row41 (i j : Ix) : U := Fin.snoc i.succAbove j
def col41 (i j : Ix) (w : W 4) : U := Fin.snoc (i.succAbove ∘ w) j

lemma relevant {i j : Ix} (h : (List.ofFn (row41 i j)).Perm (List.ofFn b0)) :
    i=4 ∧ j=0 :=
  (by decide : ∀ i j : Ix, (List.ofFn (row41 i j)).Perm (List.ofFn b0) →
    i=4 ∧ j=0) i j h

lemma ev_full (hv : v ≠ 0) : ev (witness v) (fullX v) = 0 := by
  simp only [fullX,map_sum,map_smul,smul_eq_mul,ev_mono]
  refine sum_eq_zero fun w _ => mul_eq_zero_of_right _ ?_
  by_contra hn
  exact (by decide : ¬(List.ofFn (id : U)).Perm (List.ofFn b0)) (witness_support hv hn).1

lemma select_principal (hv : v ≠ 0) {c : Ix → W 4 → K} (hc : ∀ w, c 4 w = (-v⁻¹)^invs w) :
    ev (witness v) (jtX v c) =
    ∑ w : W 4, (-v⁻¹)^invs w * witness v (row41 4 0) (col41 4 0 w) := by
  rw [jtX,map_sub,ev_full hv,sub_zero,fourOne]
  simp only [map_sum,map_smul,smul_eq_mul,ev_mono]
  rw [sum_eq_single (4:Ix)]
  · rw [sum_eq_single (0:Ix)]
    · simp only [hc,row41,col41]
    · intro j _ hj
      refine sum_eq_zero fun w _ => mul_eq_zero_of_right _ ?_
      by_contra hn
      exact hj (relevant (i:=4) (j:=j) (witness_support hv hn).1).2
    simp
  · intro i _ hi
    refine sum_eq_zero fun j _ => sum_eq_zero fun w _ => mul_eq_zero_of_right _ ?_
    by_contra hn
    exact hi (relevant (i:=i) (j:=j) (witness_support hv hn).1).1
  simp

lemma row_ops (hv : v≠0) :
    witness v (row41 4 0) = op v 3 (op v 2 (op v 1 (sel v))) := by
  let a : U := ![0,1,2,3,0]
  let b : U := ![0,1,2,0,3]
  let c : U := ![0,1,0,2,3]
  have ha : drop a 3 := by unfold drop;decide
  have hb : drop b 2 := by unfold drop;decide
  have hc : drop c 1 := by unfold drop;decide
  rw [show row41 4 0 = a by decide,witness,move_drop hv _ a 3 ha,show flipAt a 3 = b by decide,
    move_drop hv _ b 2 hb,show flipAt b 2 = c by decide,move_drop hv _ c 1 hc,
    show flipAt c 1 = b0 by decide,sorted_value _ _ b0_mono,base,ite_eq_left rfl]

lemma sel_end {b : U} (v : K) (h : b 3 = 0 ∨ b 4 = 0) : sel v b = 0 := by
  apply sel_zero
  intro he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> exact (by revert h;decide)

lemma last_zero (v : K) (b : U) (h : b 3 = 0 ∨ b 4 = 0) : op v 1 (sel v) b = 0 := by
  have he : flipAt b 1 3 = 0 ∨ flipAt b 1 4 = 0 := h
  rw [op,sel_end v he,sel_end v h,mul_zero,add_zero]

lemma op_eval (v : K) (i : I) (f : V K) (c : U) : op v i f c =
    f (flipAt c i) + rate v (c i.castSucc) (c i.succ) * f c := rfl

lemma col_ops (hv : v ≠ 0) (w : W 4) :
    witness v (row41 4 0) (col41 4 0 w) =
      sel v ![(w 0).castSucc,0,(w 1).castSucc,(w 2).castSucc,(w 3).castSucc] +
      rate v (w 1).castSucc 0 *
        sel v ![(w 0).castSucc,(w 1).castSucc,0,(w 2).castSucc,(w 3).castSucc] := by
  let b := col41 4 0 w
  have h4 : b 4 = 0 := by rfl
  have h3 : flipAt b 3 3 = 0 := by rfl
  have h4' : flipAt b 2 4 = 0 := by rfl
  rw [row_ops hv,op_eval v 3,op_eval v 2 _ b,last_zero v _ (Or.inr h4'),last_zero v _ (Or.inr h4),
    mul_zero,add_zero,mul_zero,add_zero,op_eval v 2,last_zero v _ (Or.inl h3),mul_zero,add_zero,op_eval v 1]
  have h : flipAt (flipAt b 3) 2 =
      ![(w 0).castSucc,(w 1).castSucc,0,(w 2).castSucc,(w 3).castSucc] := by
    have hb (j : Fin 4) : b j.castSucc = (w j).castSucc := by
      dsimp only [b,col41]
      rw [Fin.snoc_castSucc]
      exact Fin.succAbove_last_apply (w j)
    funext i
    fin_cases i
    · exact hb 0
    · exact hb 1
    · rfl
    · exact hb 2
    exact hb 3
  have h' : flipAt (flipAt (flipAt b 3) 2) 1 =
      ![(w 0).castSucc,0,(w 1).castSucc,(w 2).castSucc,(w 3).castSucc] := by
    rw [h]
    funext i
    fin_cases i <;> rfl
  rw [h',h]
  rfl

end Immanant
