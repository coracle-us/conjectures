import PlusFour.Combine
import PlusFour.Expand
import PlusFour.Recurrence

/-!
# Recovering the integer count

The kth power of the product A E uses exactly k copies of each
factor. Hence we take a diagonal in S,R, with a binomial weight.
-/
noncomputable section
set_option autoImplicit false
namespace PlusFour
open Finset

def diagonal (n : ℕ) (F : Jet) : ℚ :=
  ∑ k ∈ range (n+1), (n.choose k : ℚ) * raw (n-k) k k F

lemma diag_zero (n : ℕ) : diagonal n 0 = 0 := by simp [diagonal]

lemma diag_add (n : ℕ) (F U : Jet) :
    diagonal n (F + U) = diagonal n F + diagonal n U := by
  simp only [diagonal,map_add,mul_add,sum_add_distrib]

lemma diag_int (n : ℕ) (F : Jet) (z : ℤ) :
    diagonal n ((z:Jet)*F) = (z:ℚ) * diagonal n F := by
  rw [diagonal,diagonal,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [raw_int,mul_left_comm]

lemma diag_T (n : ℕ) (F : Jet) :
    diagonal n (T*F) = (n:ℚ)*diagonal (n-1) F := by
  cases n with
  | zero => simp [diagonal]
  | succ n =>
    rw [diagonal,diagonal,sum_range_succ,raw_T,Nat.sub_self,Nat.cast_zero,zero_mul,
      mul_zero,add_zero,Nat.succ_sub_one,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [raw_T,← mul_assoc,← Nat.cast_mul,← Nat.choose_mul_succ_eq,
      show n+1-k-1 = n-k by omega,Nat.cast_mul]
    ring

lemma diag_shift (n d : ℕ) (F : Jet) :
    diagonal n (T^d*F) = (n.descFactorial d:ℚ) * diagonal (n-d) F := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc,diag_T,ih,add_comm d 1,df_add,Nat.descFactorial_one,Nat.sub_sub,
      Nat.cast_mul,mul_assoc]

lemma diag_J (n : ℕ) (e : Expo) : diagonal n (J e) = ↑(freeRun n e) := by
  simp [diagonal,free_moment]

lemma diag_combined (L : List Shift) (n : ℕ) :
    diagonal n (combined L) =
      ↑((L.map fun s => s.2 * effect n s.1).sum) := by
  induction L with
  | nil => simp [combined,diag_zero]
  | cons s L ih =>
    have he : combined (s::L) = (s.2:Jet)*(T^s.1.1 * J s.1.2) + combined L := by
      simp [combined]
    rw [he,diag_add,diag_int,diag_shift,diag_J,ih,List.map_cons,List.sum_cons,effect]
    push_cast
    rfl

def entryMoment (n : ℕ) (x : Entry) : ℚ :=
  (x.c:ℚ) * n.descFactorial x.t *
    ∑ k ∈ range (n-x.t+1), ((n-x.t).choose k:ℚ) *
      (k.descFactorial x.r:ℚ)^2 * G (n-x.t-k) (k-x.r)

lemma diag_entry (n : ℕ) (x : Entry) :
    diagonal n (x.jet * core) = entryMoment n x := by
  rw [Entry.jet,mul_assoc,mul_assoc,mul_assoc,diag_int,diag_shift,entryMoment,← mul_assoc]
  congr 1
  unfold diagonal
  apply sum_congr rfl
  intro k _
  rw [shiftS,shiftR,G]
  ring

theorem diagonal_calc (n : ℕ) (L : List Entry) :
    diagonal n ((L.map Entry.jet).sum * core) = (L.map (entryMoment n)).sum := by
  induction L with
  | nil => simp [diag_zero]
  | cons x L ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      add_mul,diag_add,diag_entry,ih]

end PlusFour
