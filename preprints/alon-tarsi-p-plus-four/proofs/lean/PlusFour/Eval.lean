import PlusFour.Diagonal
import PlusFour.Table
import PlusFour.Numerator

/-!
# Integer evaluation

The table lookup is required only at total degree at most n, including
terms where a descending factorial vanishes.
-/

set_option autoImplicit false
namespace PlusFour
open Finset
open scoped Nat

def bin (m k : ℕ) := m.descFactorial k / k !

lemma bin_eq (m k : ℕ) : bin m k = m.choose k := by
  rw [bin,← Nat.choose_eq_descFactorial_div_factorial]

def entryValue (f : TableFn) (n : ℕ) (x : Entry) : ℤ :=
  x.c * n.descFactorial x.t *
    ((List.range (n-x.t+1)).map fun k =>
      (bin (n-x.t) k : ℤ) * (k.descFactorial x.r:ℤ)^2 * f (n-x.t-k) (k-x.r)).sum

def evaluate (f : TableFn) (n : ℕ) : ℤ := (numerator.map (entryValue f n)).sum

lemma range_list (n : ℕ) (g : ℕ → ℤ) :
    ((((List.range n).map g).sum : ℤ) : ℚ) = ∑ k ∈ range n, (g k:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Int.cast_add,ih,sum_range_succ]
    simp

lemma entry_cast {f : TableFn} {m : ℕ} (ha : accurate m f) {n : ℕ} (hn : n ≤ m) (x : Entry) :
    (entryValue f n x : ℚ) = entryMoment n x := by
  rw [entryValue,entryMoment,Int.cast_mul,Int.cast_mul,Int.cast_natCast,range_list]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [bin_eq]
  push_cast
  rw [ha _ _ (by omega)]

theorem eval_run {f : TableFn} {m : ℕ} (ha : accurate m f) {n : ℕ} (hn : n ≤ m) :
    run rows n vacuum = evaluate f n := by
  apply Int.cast_injective (α := ℚ)
  rw [grid_run,← diag_combined,series_identity,diagonal_calc,evaluate]
  generalize numerator = L
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,entry_cast ha hn,ih]

def fastB (n : ℕ) : ℤ := evaluate (lookup n (triangle n)) n

theorem fastB_correct (n : ℕ) : run rows n vacuum = fastB n :=
  eval_run (triangle_ok n) (le_refl _)

end PlusFour
