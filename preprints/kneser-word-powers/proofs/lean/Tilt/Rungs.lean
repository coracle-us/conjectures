import Tilt.Pair
set_option autoImplicit false
noncomputable section
namespace Tilt.Kneser
open Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {a t p r m : ℕ}


omit [DecidableEq I] in
lemma partition (x : Bin I) : #(fiber x 0)+#(fiber x 1) = Fintype.card I := by
  have h : fiber x 1 = univ.filter (fun i => ¬x i=0) := by
    ext i
    simp only [mem_fiber,mem_filter,mem_univ,true_and]
    generalize x i = v
    fin_cases v <;> decide
  rw [h, fiber,card_filter_add_card_filter_not,card_univ]

omit [DecidableEq I] in
lemma valid_binary (n : Fintype.card I=t+2*t) (x : Bin I) : valid t x ↔ #(fiber x 1)=t := by
  constructor
  · intro h; simpa using h 1
  · intro h i
    have hs := partition x
    have he : #(fiber x 0)=2*t := by omega
    fin_cases i <;> simp [he,h]

lemma base_walk (n : Fintype.card I=t+2*t) (F : Bin I → ℤ) :
    run t F m = walk t F m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    rw [run,walk,ih]
    simp [trans,move,sign,follow,any,valid_binary n]

lemma start {D : ℤ} (h : divides D 2 t m) : rung D t t m := by
  intro I _ _ n F x hx
  rw [←base_walk n,←base_walk n]
  exact h I F _ ((valid_binary n x).2 hx)

lemma lower {D : ℤ} (h : rung D t (r+1) m) : rung D t r m := by
  intro I _ _ n G v hv
  obtain ⟨F,rfl⟩ := delta_onto G
  have hN : Fintype.card (Both I) = t+2*(r+1) := by
    simp only [Both,Fintype.card_option,n]; omega
  have ha := h _ hN F (pair 0 1 v) (by simp [pair_count,hv,add_comm])
  have hb := h _ hN F (pair 1 0 v) (by simp [pair_count,hv,add_comm])
  rw [←delta_walk,←delta_walk,delta,delta,sub_sub_sub_comm]
  exact dvd_sub ha hb

lemma lower_to {D : ℤ} (h : divides D 2 t m) (hr : r ≤ t) : rung D t r m := by
  have h' (k : ℕ) : rung D t (r+k) m → rung D t r m := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun g => ih (lower g)
  apply h' (t-r)
  rw [Nat.add_sub_of_le hr]
  exact start h
end Tilt.Kneser
