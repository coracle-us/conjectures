import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Small sparse expressions

A coefficient may have either sign. A natural number key can encode
an arbitrary monomial as a product of primes. Neither sortedness nor
uniqueness of keys is required for correctness.
-/
set_option autoImplicit false
namespace PlusFour
abbrev Term := ℕ × ℤ
abbrev Sparse := List Term

namespace Sparse

variable {K : Type} [CommRing K]

def val (f : ℕ → K) (P : Sparse) : K := (P.map fun t => t.2 * f t.1).sum

def bump (f : Sparse → Sparse) (x : Term) : Sparse → Sparse
  | [] => x :: f []
  | y :: ys =>
    if x.1 < y.1 then x :: f (y::ys)
    else if y.1 < x.1 then y :: bump f x ys
    else if x.2 + y.2 = 0 then f ys
    else (x.1,x.2 + y.2) :: f ys

def plus : Sparse → Sparse → Sparse
  | [], q => q
  | x::xs, q => bump (plus xs) x q

def shift (a : Term) (P : Sparse) : Sparse :=
  P.map fun t => (a.1*t.1,a.2*t.2)

def total : List Sparse → Sparse
  | [] => []
  | p::ps => plus p (total ps)

def mul (P Q : Sparse) : Sparse := total (P.map fun t => shift t Q)

@[simp] lemma val_nil (f : ℕ → K) : val f [] = 0 := rfl
@[simp] lemma val_cons (f : ℕ → K) (x : Term) (p : Sparse) :
    val f (x::p) = x.2 * f x.1 + val f p := by simp [val]

lemma val_bump (f : ℕ → K) (p : Sparse) (G : Sparse → Sparse)
    (hg : ∀ q, val f (G q) = val f p + val f q) (x : Term) (q : Sparse) :
    val f (bump G x q) = val f (x :: p) + val f q := by
  induction q with
  | nil => simp [bump,hg]
  | cons y ys ih =>
    rw [bump]
    by_cases h₁ : x.1 < y.1
    · simp [h₁,hg,add_assoc]
    by_cases h₂ : y.1 < x.1
    · rw [ite_eq_right h₁,ite_eq_left h₂,val_cons,ih,val_cons f y,add_left_comm]
    have he : y.1 = x.1 := by omega
    rw [ite_eq_right h₁,ite_eq_right h₂]
    split_ifs with h
    · rw [hg,val_cons,val_cons,he,show y.2 = -x.2 by omega]
      rw [Int.cast_neg]
      ring
    · rw [val_cons,val_cons,val_cons,he,hg]
      simp only [Int.cast_add]
      ring

theorem val_plus (f : ℕ → K) (p q : Sparse) :
    val f (plus p q) = val f p + val f q := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons x p ih => exact val_bump f p _ ih x q

theorem val_shift (f : ℕ → K) (a : Term) (p : Sparse) :
    val f (shift a p) = a.2 * val (fun k => f (a.1*k)) p := by
  simp [shift,val,List.map_map,Function.comp_def,← List.sum_map_mul_left,mul_assoc]

theorem val_total (f : ℕ → K) (ps : List Sparse) :
    val f (total ps) = (ps.map (val f)).sum := by
  induction ps <;> simp_all [total,val_plus]

theorem val_mul (f : ℕ → K) (p q : Sparse) :
    val f (mul p q) = val (fun i => val (fun j => f (i*j)) q) p := by
  rw [mul,val_total,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => val_shift f a q)

end Sparse
end PlusFour
