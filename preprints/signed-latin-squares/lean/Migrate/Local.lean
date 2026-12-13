import Migrate.Line
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Migrate
open Finset Equiv Trail Pivot
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


variable {z j : V} {D : Edges V} {i : V} {f : Word V}

omit [Fintype V] [DecidableEq V] in
lemma ascField (hp : 5 ≤ p) (s : ℕ) (P : Prop) [Decidable P] :
    (((((if P then p else p-1) : ℕ).ascFactorial s : ℕ) : ℤ) : ZMod p) =
     (-1 : ZMod p)^s * (br (s ≤ 1 ∧ (P → s=0)) : ZMod p) := by
  match s with
  | 0 => simp
  | 1 =>
    by_cases h : P <;> simp [h,Nat.ascFactorial_succ,Nat.cast_sub (show 1 ≤ p by omega)]
  | n+2 =>
    rw [brF (fun h => by omega)]
    have ht : p ∣ ((if P then p else p-1) : ℕ).ascFactorial (n+2) := by
      by_cases h : P
      · rw [ite_eq_left h]
        exact asc_p p (by omega)
      · rw [ite_eq_right h]
        have md : ∀ t, p ∣ (p-1).ascFactorial (t+2) := by
          intro t
          induction t with
          | zero => simp [Nat.ascFactorial_succ,show p-1+1=p by omega]
          | succ t ht => exact by rw [Nat.ascFactorial_succ]; exact dvd_mul_of_dvd_right ht _
        exact md n
    obtain ⟨x,hx⟩ := ht
    simp [hx]

lemma loc (hp : 5 ≤ p) (hv : Fintype.card V = 2*p+1)
    (hj : j ≠ z) (hi : i ≠ z) (hb : row D i = p-2) (f : Word V) :
    (expanded j (rowTest z D) i f : ZMod p) =
     (-1:ZMod p)^#(marks j f) * (rowTest z (newX z j D) i f : ZMod p) := by
  classical
  simp only [rowTest,expanded,ite_eq_right hi,lineX,ok_swap hj]
  simp_rw [← br_and]
  let B := line D i
  by_cases hc : clear j (insert z B) f
  · rw [count]
    change ((Fintype.card (Completion j (insert z B) f) : ℤ) : ZMod p) = _
    rw [Fintype.card_congr (bij hc),Fintype.card_embedding_eq,Fintype.card_coe,
        Fintype.card_coe,card_avail hc,hv]
    have ht := card_taken j f
    have hm : #B = p-2 := hb
    have e : 2*p+1-(#(insert z B)+#(taken j f)) =
      (if z ∈ B then p-1 else p-2) + #(marks j f) := by
      by_cases h : z ∈ B
      · rw [insert_eq_of_mem h,ite_eq_left h]
        omega
      · rw [card_insert_of_notMem h,ite_eq_right h]
        omega
    have e' : (if z ∈ B then p-1 else p-2)+1 = (if z ∈ B then p else p-1) := by
      split <;> omega
    rw [e,Nat.add_descFactorial_eq_ascFactorial,e',ascField hp]
    simp only [show line D i = B from rfl,hc,true_and,single_marks hc,zero_marks]
  · rw [sum_eq_zero (fun g _ => brF fun h => hc (is_clear h.1 h.2)),
        brF (fun h => hc h.1)]
    simp

end Migrate
