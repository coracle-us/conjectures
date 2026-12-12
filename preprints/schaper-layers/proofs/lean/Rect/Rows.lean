/-
The substitution proof in first_row is adapted from the proof of divided_detX_pow
in AlonTarsiConstants/Transport.lean.
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes include an arbitrary divisor at the previous width and arbitrary row.
-/
import AlonTarsiConstants.Transport
import Rect.Diagonal

open Finset MvPolynomial Equiv AlonTarsiConstants
open scoped Nat

namespace Rect

variable {r k : ℕ} {a b : ℤ}

/-- Contraction using only the divisibility at width k. -/
lemma first_row (prev : ∀ d : Table k, a ∣ signed r d)
    (N : Table (k + 1)) (hb : b ∣ ∏ j, ((N (0, j))! : ℤ)) :
    b * a ∣ signed r N := by
  classical
  have ih : Divided (univ : Finset (Fin k × Fin k)) a (detX k ^ r) := by
    intro d
    simpa only [signed, mfact, Nat.cast_prod] using prev d
  unfold signed mfact
  rw [Nat.cast_prod]
  set f := detX (k + 1) ^ r with hf
  by_cases hc : f.coeff N = 0
  · rw [hc, mul_zero]; exact dvd_zero _
  have hrow : ∑ j, N (0, j) = r := coeff_detX_pow_rowSum hc 0
  -- the substituted polynomial is `S`-divided by `p^e'`
  have hsig : Divided (lowerCells k) (a) (psi k f) := by
    have e1 : psi k f = aeval (sigmaVal k) (detX k ^ r) := by
      rw [hf, map_pow, psi_detX, map_pow]
      congr 1
      exact (sigma_detX k).symm
    rw [e1]
    exact Divided.aeval ih (sigmaVal k) divided_sigmaVal_pow
  have h1 := hsig (N.erase (0, 0))
  rw [coeff_psi_detX_pow N hrow] at h1
  have hprod : ∏ w ∈ lowerCells k, (((N.erase (0, 0)) w)! : ℤ) = ∏ w ∈ lowerCells k, ((N w)! : ℤ) :=
    prod_congr rfl fun w hw => by
      have : w ≠ (0, 0) := fun h => by simp [lowerCells, h] at hw
      rw [Finsupp.erase_ne this]
  rw [hprod] at h1
  set s : ℤ := (-1) ^ (∑ j : Fin k, N (0, j.succ))
  have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have h1' : a ∣ (∏ w ∈ lowerCells k, ((N w)! : ℤ)) * f.coeff N := by
    have := h1.mul_right s
    rwa [mul_assoc, mul_assoc, hs, mul_one] at this
  rw [prod_row_zero_mul_lower, mul_assoc]
  exact mul_dvd_mul hb h1'

/-- Relabeling rows does not change divisibility. -/
lemma relabel (M : Matrix (Fin k) (Fin k) ℕ) (π : Perm (Fin k))
    (h : a ∣ signed r (expOf M)) :
    a ∣ signed r (expOf (M.submatrix π id)) := by
  have he : mfact (expOf (M.submatrix π id)) = mfact (expOf M) := by
    unfold mfact
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    exact Fintype.prod_equiv π _ _ fun _ => rfl
  change a ∣ (mfact _ : ℤ) * detCoeff r _
  rw [he, detCoeff_permRows, mul_left_comm]
  exact dvd_mul_of_dvd_right h _

theorem any_row (prev : ∀ d : Table k, a ∣ signed r d) (N : Table (k + 1)) (i : Fin (k + 1))
    (hb : b ∣ ∏ j, ((N (i, j))! : ℤ)) : b * a ∣ signed r N := by
  let M := Matrix.of (fun x y : Fin (k + 1) => N (x, y))
  let π := Equiv.swap 0 i
  have h1 : b ∣ ∏ j, (((expOf (M.submatrix π id)) (0, j))! : ℤ) := by
    simpa [M, π] using hb
  have h2 := relabel _ π (first_row prev _ h1)
  have h3 : expOf ((M.submatrix π id).submatrix π id) = N := by
    ext ⟨j,l⟩
    simp [M, π]
  rwa [h3] at h2

theorem contract (prev : ∀ d : Table k, a ∣ signed r d) (p : ℕ)
    (N : Table (k + 1)) : (p : ℤ) ^ factorialMin p r (k + 1) * a ∣ signed r N := by
  by_cases h : (detX (k + 1) ^ r).coeff N = 0
  · simp [signed, h]
  refine first_row prev N ?_
  exact_mod_cast pow_factorialMin_dvd (p := p) (fun j => N (0, j)) (coeff_detX_pow_rowSum h 0)

/-- A row with a zero pays the factorial cost at the *previous* width. -/
theorem zero_entry (prev : ∀ d : Table k, a ∣ signed r d) (p : ℕ)
    (N : Table (k + 1)) (i j : Fin (k + 1)) (hij : N (i, j) = 0) :
    (p : ℤ) ^ factorialMin p r k * a ∣ signed r N := by
  by_cases h : (detX (k + 1) ^ r).coeff N = 0
  · simp [signed, h]
  have hs := coeff_detX_pow_rowSum h i
  refine any_row prev N i ?_
  rw [Fin.prod_univ_succAbove _ j, hij, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [Fin.sum_univ_succAbove _ j, hij, zero_add] at hs
  exact_mod_cast pow_factorialMin_dvd (p := p) (fun l => N (i, j.succAbove l)) hs

end Rect
