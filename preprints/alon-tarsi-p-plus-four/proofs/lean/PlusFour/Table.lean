import PlusFour.Recurrence

/-!
# An integer triangular table

Each row has fixed total index i+k, with k increasing across the row.
The newest row is at the head of the list. All lookups have a default
for terms multiplied by a vanishing coefficient.
-/
set_option autoImplicit false
namespace PlusFour

abbrev Triangle := List (List ℤ)
abbrev TableFn := ℕ → ℕ → ℤ

def lookup (n : ℕ) (L : Triangle) (i k : ℕ) : ℤ :=
  (L.getD (n - (i+k)) []).getD k 0

def nextG (f : TableFn) : TableFn
  | 0,0 => 1
  | 0,k+1 => -((k:ℤ)+3)*(k+1)*f 0 k + 6*(k:ℤ)^2*(k+1)*f 0 (k-1)
  | i+1,k =>
      (4*(i:ℤ)+12)*f i k + (24*(i:ℤ)-4*i*↑(i-1))*f (i-1) k -
      96*(i:ℤ)*↑(i-1)*f (i-2) k -
      (k:ℤ)^2*(f (i+1) (k-1) + 24*f i (k-1))

def triangle : ℕ → Triangle
  | 0 => [[1]]
  | n+1 =>
    let L := triangle n
    ((List.range (n+2)).map (fun k => nextG (lookup n L) (n+1-k) k)) :: L

def accurate (n : ℕ) (f : TableFn) : Prop :=
  ∀ i k, i+k ≤ n → (f i k : ℚ) = G i k

lemma nextG_acc {n : ℕ} {f : TableFn} (ha : accurate n f)
    (i k : ℕ) (h : i+k ≤ n+1) : (nextG f i k : ℚ) = G i k := by
  cases i with
  | zero =>
    cases k with
    | zero => rw [nextG,Int.cast_one,rec_start]
    | succ k =>
      rw [nextG,rec_k]
      push_cast
      rw [ha _ _ (by omega),ha 0 (k-1) (by omega)]
  | succ i =>
    rw [nextG,rec_i]
    push_cast
    rw [ha i k (by omega),ha (i-1) k (by omega),
      ha (i-2) k (by omega),ha i (k-1) (by omega)]
    by_cases h₀ : k = 0
    · subst k
      simp
    · rw [ha (i+1) (k-1) (by omega)]

theorem triangle_ok (n : ℕ) : accurate n (lookup n (triangle n)) := by
  induction n with
  | zero =>
    intro i k h
    rw [show i = 0 by omega,show k = 0 by omega,rec_start]
    exact Int.cast_one
  | succ n ih =>
    intro i k h
    by_cases he : i+k = n+1
    · rw [lookup,triangle,he,Nat.sub_self,List.getD_cons_zero,List.getD_eq_getElem?_getD,
        List.getElem?_map,List.getElem?_range (by omega : k < n+2)]
      simp only [Option.map_some,Option.getD_some,show n+1-k = i by omega]
      exact nextG_acc ih i k h
    · have ht : i+k ≤ n := by omega
      rw [lookup,triangle,show n+1-(i+k) = n-(i+k)+1 by omega,List.getD_cons_succ]
      exact ih _ _ ht

end PlusFour
