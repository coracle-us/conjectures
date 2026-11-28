import Conjectures.GyiresConjecture20.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Gyires's Conjecture 20 at Order `n = 4`: Analytic & Algebraic Engine (Lemmas L1–L9)

All exact algebraic and analytic lemmas for the complete resolution of the stronger
single-term Gyires inequality `3 * per(A * Aᵀ) ≤ 32 * per(A)^2` on `Ω_4`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace GyiresConjecture20
namespace Order4

/-! ## Section 1: Explicit Permutations of `Fin 3` and `Fin 4` -/

def perm3Val (k : Fin 6) (i : Fin 3) : Fin 3 :=
  match k.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0
  | _, _ => i

def perm3InvVal (k : Fin 6) (i : Fin 3) : Fin 3 :=
  match k.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0
  | _, _ => i

def perm3OfFin (k : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := perm3Val k
  invFun := perm3InvVal k
  left_inv := by revert k; decide
  right_inv := by revert k; decide

def finOfPerm3 (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  match σ 0, σ 1 with
  | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2
  | 1, 2 => 3 | 2, 0 => 4 | 2, 1 => 5
  | _, _ => 0

lemma perm3_left_inv (k : Fin 6) : finOfPerm3 (perm3OfFin k) = k := by revert k; decide

lemma perm3_right_inv (σ : Equiv.Perm (Fin 3)) : perm3OfFin (finOfPerm3 σ) = σ := by
  ext i
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize ha : σ 0 = a at h01 h02
  generalize hb : σ 1 = b at h01 h12
  generalize hc : σ 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [finOfPerm3, perm3OfFin, perm3Val] <;>
    fin_cases i <;> simp_all

def perm3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := perm3OfFin
  invFun := finOfPerm3
  left_inv := perm3_left_inv
  right_inv := perm3_right_inv

lemma fin6_sum (f : Fin 6 → ℝ) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]; simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

lemma permanent_fin3 (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X.permanent =
      X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
      X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0 +
      X 0 2 * X 1 0 * X 2 1 + X 0 2 * X 1 1 * X 2 0 := by
  rw [permanent_eq_sum_row, ← Fintype.sum_equiv perm3Equiv _ _ (fun _ => rfl), fin6_sum]
  simp only [Fin.prod_univ_three, perm3Equiv, Equiv.coe_fn_mk, perm3OfFin]
  rfl

def perm4Val (k : Fin 24) (i : Fin 4) : Fin 4 :=
  match k.val, i.val with
  | 0,  0 => 0 | 0,  1 => 1 | 0,  2 => 2 | 0,  3 => 3
  | 1,  0 => 0 | 1,  1 => 1 | 1,  2 => 3 | 1,  3 => 2
  | 2,  0 => 0 | 2,  1 => 2 | 2,  2 => 1 | 2,  3 => 3
  | 3,  0 => 0 | 3,  1 => 2 | 3,  2 => 3 | 3,  3 => 1
  | 4,  0 => 0 | 4,  1 => 3 | 4,  2 => 1 | 4,  3 => 2
  | 5,  0 => 0 | 5,  1 => 3 | 5,  2 => 2 | 5,  3 => 1
  | 6,  0 => 1 | 6,  1 => 0 | 6,  2 => 2 | 6,  3 => 3
  | 7,  0 => 1 | 7,  1 => 0 | 7,  2 => 3 | 7,  3 => 2
  | 8,  0 => 1 | 8,  1 => 2 | 8,  2 => 0 | 8,  3 => 3
  | 9,  0 => 1 | 9,  1 => 2 | 9,  2 => 3 | 9,  3 => 0
  | 10, 0 => 1 | 10, 1 => 3 | 10, 2 => 0 | 10, 3 => 2
  | 11, 0 => 1 | 11, 1 => 3 | 11, 2 => 2 | 11, 3 => 0
  | 12, 0 => 2 | 12, 1 => 0 | 12, 2 => 1 | 12, 3 => 3
  | 13, 0 => 2 | 13, 1 => 0 | 13, 2 => 3 | 13, 3 => 1
  | 14, 0 => 2 | 14, 1 => 1 | 14, 2 => 0 | 14, 3 => 3
  | 15, 0 => 2 | 15, 1 => 1 | 15, 2 => 3 | 15, 3 => 0
  | 16, 0 => 2 | 16, 1 => 3 | 16, 2 => 0 | 16, 3 => 1
  | 17, 0 => 2 | 17, 1 => 3 | 17, 2 => 1 | 17, 3 => 0
  | 18, 0 => 3 | 18, 1 => 0 | 18, 2 => 1 | 18, 3 => 2
  | 19, 0 => 3 | 19, 1 => 0 | 19, 2 => 2 | 19, 3 => 1
  | 20, 0 => 3 | 20, 1 => 1 | 20, 2 => 0 | 20, 3 => 2
  | 21, 0 => 3 | 21, 1 => 1 | 21, 2 => 2 | 21, 3 => 0
  | 22, 0 => 3 | 22, 1 => 2 | 22, 2 => 0 | 22, 3 => 1
  | 23, 0 => 3 | 23, 1 => 2 | 23, 2 => 1 | 23, 3 => 0
  | _, _ => i

def perm4InvVal (k : Fin 24) (i : Fin 4) : Fin 4 :=
  match k.val, i.val with
  | 0,  0 => 0 | 0,  1 => 1 | 0,  2 => 2 | 0,  3 => 3
  | 1,  0 => 0 | 1,  1 => 1 | 1,  2 => 3 | 1,  3 => 2
  | 2,  0 => 0 | 2,  1 => 2 | 2,  2 => 1 | 2,  3 => 3
  | 3,  0 => 0 | 3,  1 => 3 | 3,  2 => 1 | 3,  3 => 2
  | 4,  0 => 0 | 4,  1 => 2 | 4,  2 => 3 | 4,  3 => 1
  | 5,  0 => 0 | 5,  1 => 3 | 5,  2 => 2 | 5,  3 => 1
  | 6,  0 => 1 | 6,  1 => 0 | 6,  2 => 2 | 6,  3 => 3
  | 7,  0 => 1 | 7,  1 => 0 | 7,  2 => 3 | 7,  3 => 2
  | 8,  0 => 2 | 8,  1 => 0 | 8,  2 => 1 | 8,  3 => 3
  | 9,  0 => 3 | 9,  1 => 0 | 9,  2 => 1 | 9,  3 => 2
  | 10, 0 => 2 | 10, 1 => 0 | 10, 2 => 3 | 10, 3 => 1
  | 11, 0 => 3 | 11, 1 => 0 | 11, 2 => 2 | 11, 3 => 1
  | 12, 0 => 1 | 12, 1 => 2 | 12, 2 => 0 | 12, 3 => 3
  | 13, 0 => 1 | 13, 1 => 3 | 13, 2 => 0 | 13, 3 => 2
  | 14, 0 => 2 | 14, 1 => 1 | 14, 2 => 0 | 14, 3 => 3
  | 15, 0 => 3 | 15, 1 => 1 | 15, 2 => 0 | 15, 3 => 2
  | 16, 0 => 2 | 16, 1 => 3 | 16, 2 => 0 | 16, 3 => 1
  | 17, 0 => 3 | 17, 1 => 2 | 17, 2 => 0 | 17, 3 => 1
  | 18, 0 => 1 | 18, 1 => 2 | 18, 2 => 3 | 18, 3 => 0
  | 19, 0 => 1 | 19, 1 => 3 | 19, 2 => 2 | 19, 3 => 0
  | 20, 0 => 2 | 20, 1 => 1 | 20, 2 => 3 | 20, 3 => 0
  | 21, 0 => 3 | 21, 1 => 1 | 21, 2 => 2 | 21, 3 => 0
  | 22, 0 => 2 | 22, 1 => 3 | 22, 2 => 1 | 22, 3 => 0
  | 23, 0 => 3 | 23, 1 => 2 | 23, 2 => 1 | 23, 3 => 0
  | _, _ => i

def perm4OfFin (k : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := perm4Val k
  invFun := perm4InvVal k
  left_inv := by revert k; decide
  right_inv := by revert k; decide

def finOfPerm4 (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  match σ 0, σ 1, σ 2 with
  | 0, 1, 2 => 0  | 0, 1, 3 => 1  | 0, 2, 1 => 2  | 0, 2, 3 => 3
  | 0, 3, 1 => 4  | 0, 3, 2 => 5  | 1, 0, 2 => 6  | 1, 0, 3 => 7
  | 1, 2, 0 => 8  | 1, 2, 3 => 9  | 1, 3, 0 => 10 | 1, 3, 2 => 11
  | 2, 0, 1 => 12 | 2, 0, 3 => 13 | 2, 1, 0 => 14 | 2, 1, 3 => 15
  | 2, 3, 0 => 16 | 2, 3, 1 => 17 | 3, 0, 1 => 18 | 3, 0, 2 => 19
  | 3, 1, 0 => 20 | 3, 1, 2 => 21 | 3, 2, 0 => 22 | 3, 2, 1 => 23
  | _, _, _ => 0

lemma perm4_left_inv (k : Fin 24) : finOfPerm4 (perm4OfFin k) = k := by revert k; decide

lemma perm4_right_inv (σ : Equiv.Perm (Fin 4)) : perm4OfFin (finOfPerm4 σ) = σ := by
  have hinj : Function.Injective perm4OfFin := Function.LeftInverse.injective perm4_left_inv
  have hcard : Fintype.card (Fin 24) = Fintype.card (Equiv.Perm (Fin 4)) := by
    simp [Fintype.card_perm]; rfl
  have hsurj : Function.Surjective perm4OfFin :=
    ((Fintype.bijective_iff_injective_and_card perm4OfFin).mpr ⟨hinj, hcard⟩).2
  obtain ⟨k, rfl⟩ := hsurj σ
  rw [perm4_left_inv]

def perm4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) where
  toFun := perm4OfFin
  invFun := finOfPerm4
  left_inv := perm4_left_inv
  right_inv := perm4_right_inv

lemma fin24_sum (f : Fin 24 → ℝ) :
    ∑ k : Fin 24, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 +
      f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  have hu : (Finset.univ : Finset (Fin 24)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [hu]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

lemma permanent_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 * M 3 3 + M 0 0 * M 1 1 * M 2 3 * M 3 2 +
      M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 +
      M 0 0 * M 1 3 * M 2 1 * M 3 2 + M 0 0 * M 1 3 * M 2 2 * M 3 1 +
      M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 +
      M 0 1 * M 1 2 * M 2 0 * M 3 3 + M 0 1 * M 1 2 * M 2 3 * M 3 0 +
      M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 +
      M 0 2 * M 1 0 * M 2 1 * M 3 3 + M 0 2 * M 1 0 * M 2 3 * M 3 1 +
      M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 +
      M 0 2 * M 1 3 * M 2 0 * M 3 1 + M 0 2 * M 1 3 * M 2 1 * M 3 0 +
      M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 +
      M 0 3 * M 1 1 * M 2 0 * M 3 2 + M 0 3 * M 1 1 * M 2 2 * M 3 0 +
      M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 := by
  rw [permanent_eq_sum_row, ← Fintype.sum_equiv perm4Equiv _ _ (fun _ => rfl), fin24_sum]
  simp only [Fin.prod_univ_four, perm4Equiv, Equiv.coe_fn_mk, perm4OfFin]
  rfl

/-- Lift a permutation of `Fin 3` to a permutation of `Fin 4` fixing `0`. -/
def liftPerm3 (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun i := Fin.cases 0 (fun j => (τ j).succ) i
  invFun i := Fin.cases 0 (fun j => (τ.symm j).succ) i
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

/-! ## Section 2: Walsh–Hadamard Matrix `H4` and Parametrization (Lemma L1) -/

noncomputable section

/-- The symmetric orthogonal `4 × 4` Walsh–Hadamard matrix `H4`, defined directly by coordinates
so concrete entries reduce definitionally without `vecHead`/`vecTail`. -/
def H4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∨ j = 0 ∨ i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Block-diagonal embedding `diag(1, X)` for `X : Matrix (Fin 3) (Fin 3) ℝ`. -/
def blockDiag1 (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => X 0 0 | 1, 2 => X 0 1 | 1, 3 => X 0 2
    | 2, 1 => X 1 0 | 2, 2 => X 1 1 | 2, 3 => X 1 2
    | 3, 1 => X 2 0 | 3, 2 => X 2 1 | 3, 3 => X 2 2
    | _, _ => 0

/-- Block-diagonal embedding `diag(0, X)` for `X : Matrix (Fin 3) (Fin 3) ℝ`. -/
def blockDiag0 (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 1, 1 => X 0 0 | 1, 2 => X 0 1 | 1, 3 => X 0 2
    | 2, 1 => X 1 0 | 2, 2 => X 1 1 | 2, 3 => X 1 2
    | 3, 1 => X 2 0 | 3, 2 => X 2 1 | 3, 3 => X 2 2
    | _, _ => 0

/-- Extract the bottom-right `3 × 3` Walsh block of `H4 * A * H4`. -/
def walshBlock (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (H4 * A * H4) i.succ j.succ

/-- Quartic row-pair and column-pair sums of `X : Matrix (Fin 3) (Fin 3) ℝ`. -/
def Qrow (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ((X i 0)^2 * (X i 1)^2 + (X i 0)^2 * (X i 2)^2 + (X i 1)^2 * (X i 2)^2)

def Qcol (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ j : Fin 3, ((X 0 j)^2 * (X 1 j)^2 + (X 0 j)^2 * (X 2 j)^2 + (X 1 j)^2 * (X 2 j)^2)

def Qmat (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Qrow X + Qcol X

lemma H4_transpose : H4ᵀ = H4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H4]

lemma H4_mul_self : H4 * H4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma H4_J4_H4 : H4 * J_mat 4 * H4 = blockDiag1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [H4, J_mat, blockDiag1, Matrix.mul_apply, Fin.sum_univ_four]; try norm_num)

lemma blockDiag1_transpose (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockDiag1 X)ᵀ = blockDiag1 Xᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1]

lemma blockDiag1_mul (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiag1 X * blockDiag1 Y = blockDiag1 (X * Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

lemma blockDiag1_sub_zero (X : Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiag1 X - blockDiag1 0 = blockDiag0 X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1, blockDiag0]

/-- Explicit 16-entry formula for `H4 * blockDiag0 X * H4` (instant reduction!). -/
def walshE (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) : ℝ :=
  let s0 (k : Fin 4) : ℝ := if k = 0 ∨ k = 1 then 1 else -1
  let s1 (k : Fin 4) : ℝ := if k = 0 ∨ k = 2 then 1 else -1
  let s2 (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 1 else -1
  (s0 i * (s0 j * X 0 0 + s1 j * X 0 1 + s2 j * X 0 2) +
   s1 i * (s0 j * X 1 0 + s1 j * X 1 1 + s2 j * X 1 2) +
   s2 i * (s0 j * X 2 0 + s1 j * X 2 1 + s2 j * X 2 2)) / 4

lemma H4_blockDiag0_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) :
    (H4 * blockDiag0 X * H4) i j = walshE X i j := by
  fin_cases i <;> fin_cases j <;>
    simp [H4, blockDiag0, walshE, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma H4_blockDiag1_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) :
    (H4 * blockDiag1 X * H4) i j = 1 / 4 + walshE X i j := by
  fin_cases i <;> fin_cases j <;>
    simp [H4, blockDiag1, walshE, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma H4_mul_A_mul_H4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    H4 * A * H4 = blockDiag1 (walshBlock A) := by
  have hr0 := hA.row_sum 0; have hr1 := hA.row_sum 1
  have hr2 := hA.row_sum 2; have hr3 := hA.row_sum 3
  have hc0 := hA.col_sum 0; have hc1 := hA.col_sum 1
  have hc2 := hA.col_sum 2; have hc3 := hA.col_sum 3
  simp only [Fin.sum_univ_four] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [blockDiag1, walshBlock, Matrix.mul_apply, Fin.sum_univ_four, H4]
  all_goals linarith

lemma A_eq_H4_blockDiag1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    A = H4 * blockDiag1 (walshBlock A) * H4 := by
  rw [← H4_mul_A_mul_H4 hA]
  calc A = 1 * A * 1 := by simp
    _ = (H4 * H4) * A * (H4 * H4) := by rw [H4_mul_self]
    _ = H4 * (H4 * A * H4) * H4 := by simp only [Matrix.mul_assoc]

lemma A_sub_J4_eq_H4_blockDiag0 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    A - J_mat 4 = H4 * blockDiag0 (walshBlock A) * H4 := by
  have hJ : J_mat 4 = H4 * blockDiag1 0 * H4 := by
    rw [← H4_J4_H4]
    calc J_mat 4 = 1 * J_mat 4 * 1 := by simp
      _ = (H4 * H4) * J_mat 4 * (H4 * H4) := by rw [H4_mul_self]
      _ = H4 * (H4 * J_mat 4 * H4) * H4 := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [A_eq_H4_blockDiag1 hA, hJ]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, blockDiag1_sub_zero]

lemma AAT_eq_H4_blockDiag1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    A * Aᵀ = H4 * blockDiag1 (walshBlock A * (walshBlock A)ᵀ) * H4 := by
  conv_lhs => rw [A_eq_H4_blockDiag1 hA]
  simp only [Matrix.transpose_mul, H4_transpose, blockDiag1_transpose, Matrix.mul_assoc]
  have h1 : H4 * (H4 * (blockDiag1 (walshBlock A)ᵀ * H4)) =
      (H4 * H4) * (blockDiag1 (walshBlock A)ᵀ * H4) := by simp only [Matrix.mul_assoc]
  rw [h1, H4_mul_self, Matrix.one_mul]
  have h2 : blockDiag1 (walshBlock A) * (blockDiag1 (walshBlock A)ᵀ * H4) =
      (blockDiag1 (walshBlock A) * blockDiag1 (walshBlock A)ᵀ) * H4 := by
    simp only [Matrix.mul_assoc]
  rw [h2, blockDiag1_mul]

lemma frobNormSq_H4_blockDiag0 (X : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq (H4 * blockDiag0 X * H4) = frobNormSq X := by
  rw [frobNormSq_eq_trace_mul_transpose, frobNormSq_eq_trace_mul_transpose]
  have htr : (H4 * blockDiag0 X * H4) * (H4 * blockDiag0 X * H4)ᵀ =
      H4 * (blockDiag0 X * (blockDiag0 X)ᵀ) * H4 := by
    simp only [Matrix.transpose_mul, H4_transpose, Matrix.mul_assoc]
    have h1 : H4 * (H4 * ((blockDiag0 X)ᵀ * H4)) =
        (H4 * H4) * ((blockDiag0 X)ᵀ * H4) := by simp only [Matrix.mul_assoc]
    rw [h1, H4_mul_self, Matrix.one_mul]
  rw [htr, Matrix.trace_mul_cycle, H4_mul_self, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    blockDiag0, Fin.sum_univ_four, Fin.sum_univ_three]

lemma frobNormSq_sub_J4_eq_walsh {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    frobNormSq (A - J_mat 4) = frobNormSq (walshBlock A) := by
  rw [A_sub_J4_eq_H4_blockDiag0 hA, frobNormSq_H4_blockDiag0]

/-- Lemma L1(b): Every row of `Y = walshBlock A` has `ℓ₁`-norm at most `1`. -/
lemma walsh_l1_row {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (a : Fin 3) :
    |walshBlock A a 0| + |walshBlock A a 1| + |walshBlock A a 2| ≤ 1 := by
  set Y := walshBlock A
  have hnn : ∀ i j : Fin 4, 0 ≤ 1 / 4 + walshE Y i j := fun i j => by
    rw [← H4_blockDiag1_apply Y i j, ← A_eq_H4_blockDiag1 hA]; exact hA.nonneg i j
  have h00 := hnn 0 0; have h01 := hnn 0 1; have h02 := hnn 0 2; have h03 := hnn 0 3
  have h10 := hnn 1 0; have h11 := hnn 1 1; have h12 := hnn 1 2; have h13 := hnn 1 3
  have h20 := hnn 2 0; have h21 := hnn 2 1; have h22 := hnn 2 2; have h23 := hnn 2 3
  have h30 := hnn 3 0; have h31 := hnn 3 1; have h32 := hnn 3 2; have h33 := hnn 3 3
  simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] at h00 h01 h02 h03
  simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] at h10 h11 h12 h13
  simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] at h20 h21 h22 h23
  simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] at h30 h31 h32 h33
  have hrow_abs : ∀ x0 x1 x2 : ℝ,
      x0 + x1 + x2 ≤ 1 → x0 - x1 - x2 ≤ 1 → -x0 + x1 - x2 ≤ 1 → -x0 - x1 + x2 ≤ 1 →
      -x0 - x1 - x2 ≤ 1 → -x0 + x1 + x2 ≤ 1 → x0 - x1 + x2 ≤ 1 → x0 + x1 - x2 ≤ 1 →
      |x0| + |x1| + |x2| ≤ 1 := by
    intro x0 x1 x2 p0 p1 p2 p3 n0 n1 n2 n3
    rcases le_or_gt 0 x0 with hx0 | hx0 <;> rcases le_or_gt 0 x1 with hx1 | hx1 <;>
      rcases le_or_gt 0 x2 with hx2 | hx2
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1, abs_of_nonneg hx2]; exact p0
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1, abs_of_neg hx2]; linarith only [n3]
    · rw [abs_of_nonneg hx0, abs_of_neg hx1, abs_of_nonneg hx2]; linarith only [n2]
    · rw [abs_of_nonneg hx0, abs_of_neg hx1, abs_of_neg hx2]; linarith only [p1]
    · rw [abs_of_neg hx0, abs_of_nonneg hx1, abs_of_nonneg hx2]; linarith only [n1]
    · rw [abs_of_neg hx0, abs_of_nonneg hx1, abs_of_neg hx2]; linarith only [p2]
    · rw [abs_of_neg hx0, abs_of_neg hx1, abs_of_nonneg hx2]; linarith only [p3]
    · rw [abs_of_neg hx0, abs_of_neg hx1, abs_of_neg hx2]; linarith only [n0]
  fin_cases a
  · change |Y 0 0| + |Y 0 1| + |Y 0 2| ≤ 1
    exact hrow_abs (Y 0 0) (Y 0 1) (Y 0 2)
      (by linarith only [h20, h30]) (by linarith only [h21, h31])
      (by linarith only [h22, h32]) (by linarith only [h23, h33])
      (by linarith only [h00, h10]) (by linarith only [h01, h11])
      (by linarith only [h02, h12]) (by linarith only [h03, h13])
  · change |Y 1 0| + |Y 1 1| + |Y 1 2| ≤ 1
    exact hrow_abs (Y 1 0) (Y 1 1) (Y 1 2)
      (by linarith only [h10, h30]) (by linarith only [h11, h31])
      (by linarith only [h12, h32]) (by linarith only [h13, h33])
      (by linarith only [h00, h20]) (by linarith only [h01, h21])
      (by linarith only [h02, h22]) (by linarith only [h03, h23])
  · change |Y 2 0| + |Y 2 1| + |Y 2 2| ≤ 1
    exact hrow_abs (Y 2 0) (Y 2 1) (Y 2 2)
      (by linarith only [h10, h20]) (by linarith only [h11, h21])
      (by linarith only [h12, h22]) (by linarith only [h13, h23])
      (by linarith only [h00, h30]) (by linarith only [h01, h31])
      (by linarith only [h02, h32]) (by linarith only [h03, h33])

lemma walshBlock_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    walshBlock Aᵀ = (walshBlock A)ᵀ := by
  ext i j
  simp only [walshBlock, Matrix.of_apply, Matrix.transpose_apply]
  have h : (H4 * Aᵀ * H4) = (H4 * A * H4)ᵀ := by
    simp only [Matrix.transpose_mul, H4_transpose, Matrix.mul_assoc]
  rw [h, Matrix.transpose_apply]

lemma walsh_l1_col {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) (b : Fin 3) :
    |walshBlock A 0 b| + |walshBlock A 1 b| + |walshBlock A 2 b| ≤ 1 := by
  simpa [walshBlock_transpose] using walsh_l1_row hA.transpose b

lemma H4_submatrix_liftPerm3 (τ : Equiv.Perm (Fin 3)) (i j : Fin 4) :
    H4 i (liftPerm3 τ j) = H4 (liftPerm3 τ.symm i) j := by
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [liftPerm3]
  · intro j'; simp [liftPerm3, H4]
  · intro i'; simp [liftPerm3, H4]
  · intro i' j'
    simp only [liftPerm3, Equiv.coe_fn_mk, Fin.cases_succ, H4, Matrix.of_apply,
      Fin.succ_ne_zero, false_or, Fin.succ_inj, Equiv.symm_apply_eq]

lemma walshBlock_submatrix_liftPerm3 (A : Matrix (Fin 4) (Fin 4) ℝ) (τ : Equiv.Perm (Fin 3)) :
    walshBlock (A.submatrix (liftPerm3 τ) id) = (walshBlock A).submatrix τ id := by
  ext i j
  simp only [walshBlock, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  have h1 : ∀ k : Fin 4,
      (∑ l : Fin 4, H4 i.succ l * A (liftPerm3 τ l) k) =
      ∑ l : Fin 4, H4 (τ i).succ l * A l k := by
    intro k
    rw [← Equiv.sum_comp (liftPerm3 τ) (fun l => H4 (τ i).succ l * A l k)]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [H4_submatrix_liftPerm3 τ (τ i).succ l]
    simp [liftPerm3]
  simp_rw [h1]

lemma walsh_exists_sorted {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    ∃ A' : Matrix (Fin 4) (Fin 4) ℝ,
      IsDoublyStochastic A' ∧
      A'.permanent = A.permanent ∧
      (A' * A'ᵀ).permanent = (A * Aᵀ).permanent ∧
      frobNormSq (A' - J_mat 4) = frobNormSq (A - J_mat 4) ∧
      (walshBlock A' * (walshBlock A')ᵀ) 2 2 ≤ (walshBlock A' * (walshBlock A')ᵀ) 1 1 ∧
      (walshBlock A' * (walshBlock A')ᵀ) 1 1 ≤ (walshBlock A' * (walshBlock A')ᵀ) 0 0 := by
  set Y := walshBlock A
  set R : Fin 3 → ℝ := fun i => (Y * Yᵀ) i i
  have hex : ∃ τ : Equiv.Perm (Fin 3), R (τ 2) ≤ R (τ 1) ∧ R (τ 1) ≤ R (τ 0) := by
    rcases le_total (R 0) (R 1) with h01 | h10
    · rcases le_total (R 1) (R 2) with h12 | h21
      · exact ⟨perm3OfFin 5, by simp [perm3OfFin, perm3Val]; linarith,
          by simp [perm3OfFin, perm3Val]; linarith⟩
      · rcases le_total (R 0) (R 2) with h02 | h20
        · exact ⟨perm3OfFin 3, by simp [perm3OfFin, perm3Val]; linarith,
            by simp [perm3OfFin, perm3Val]; linarith⟩
        · exact ⟨perm3OfFin 2, by simp [perm3OfFin, perm3Val]; linarith,
            by simp [perm3OfFin, perm3Val]; linarith⟩
    · rcases le_total (R 0) (R 2) with h02 | h20
      · exact ⟨perm3OfFin 4, by simp [perm3OfFin, perm3Val]; linarith,
          by simp [perm3OfFin, perm3Val]; linarith⟩
      · rcases le_total (R 1) (R 2) with h12 | h21
        · exact ⟨perm3OfFin 1, by simp [perm3OfFin, perm3Val]; linarith,
            by simp [perm3OfFin, perm3Val]; linarith⟩
        · exact ⟨perm3OfFin 0, by simp [perm3OfFin, perm3Val]; linarith,
            by simp [perm3OfFin, perm3Val]; linarith⟩
  rcases hex with ⟨τ, h21, h10⟩
  let σ := liftPerm3 τ
  let A' := A.submatrix σ id
  refine ⟨A', hA.submatrix_perm σ 1, permanent_submatrix_perm A σ 1,
    permanent_mul_transpose_submatrix_perm A σ 1, ?_, ?_, ?_⟩
  · unfold frobNormSq
    have hJ : ∀ i j : Fin 4, (A' - J_mat 4) i j = (A - J_mat 4) (σ i) j := fun i j => by
      simp [A', J_mat]
    simp_rw [hJ]
    exact Equiv.sum_comp σ (fun i => ∑ j : Fin 4, ((A - J_mat 4) i j) ^ 2)
  · have hY' : walshBlock A' = Y.submatrix τ id := walshBlock_submatrix_liftPerm3 A τ
    simpa [hY', R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] using h21
  · have hY' : walshBlock A' = Y.submatrix τ id := walshBlock_submatrix_liftPerm3 A τ
    simpa [hY', R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] using h10

/-! ## Section 3: Exact Degree-4 Permanent & Moment Identities (Lemma L2) -/

private lemma perm_core_split (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ) :
    (((1 + a0)*(1 + a1) - (b0 + c0)*(b1 + c1)) / 8) * (((1 - a2)*(1 - a3) - (b2 - c2)*(b3 - c3)) / 8) +
    (((1 + a0)*(1 + a2) - (b0 + c0)*(b2 + c2)) / 8) * (((1 - a1)*(1 - a3) - (b1 - c1)*(b3 - c3)) / 8) +
    (((1 + a0)*(1 + a3) - (b0 + c0)*(b3 + c3)) / 8) * (((1 - a1)*(1 - a2) - (b1 - c1)*(b2 - c2)) / 8) +
    (((1 + a1)*(1 + a2) - (b1 + c1)*(b2 + c2)) / 8) * (((1 - a0)*(1 - a3) - (b0 - c0)*(b3 - c3)) / 8) +
    (((1 + a1)*(1 + a3) - (b1 + c1)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a2) - (b0 - c0)*(b2 - c2)) / 8) +
    (((1 + a2)*(1 + a3) - (b2 + c2)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a1) - (b0 - c0)*(b1 - c1)) / 8) =
    (((1 + a0)*(1 + a1)*(1 - a2)*(1 - a3) + (1 + a0)*(1 + a2)*(1 - a1)*(1 - a3) +
      (1 + a0)*(1 + a3)*(1 - a1)*(1 - a2) + (1 + a1)*(1 + a2)*(1 - a0)*(1 - a3) +
      (1 + a1)*(1 + a3)*(1 - a0)*(1 - a2) + (1 + a2)*(1 + a3)*(1 - a0)*(1 - a1)) +
     ((-2) * (b0*b1 + b0*b2 + b0*b3 + b1*b2 + b1*b3 + b2*b3)) +
     ((-2) * (c0*c1 + c0*c2 + c0*c3 + c1*c2 + c1*c3 + c2*c3)) +
     ((-2) * (a0*a1*b2*b3 + a0*a2*b1*b3 + a0*a3*b1*b2 + a1*a2*b0*b3 + a1*a3*b0*b2 + a2*a3*b0*b1)) +
     ((-2) * (a0*a1*c2*c3 + a0*a2*c1*c3 + a0*a3*c1*c2 + a1*a2*c0*c3 + a1*a3*c0*c2 + a2*a3*c0*c1)) +
     (2 * ((a0 + a1)*(b2*c3 + b3*c2) + (a2 + a3)*(b0*c1 + b1*c0) +
           (a0 + a2)*(b1*c3 + b3*c1) + (a1 + a3)*(b0*c2 + b2*c0) +
           (a0 + a3)*(b1*c2 + b2*c1) + (a1 + a2)*(b0*c3 + b3*c0))) +
     (6 * (b0*b1*b2*b3)) + (6 * (c0*c1*c2*c3)) +
     (2 * (b0*b1*c2*c3 + b0*b2*c1*c3 + b0*b3*c1*c2 + b1*b2*c0*c3 + b1*b3*c0*c2 + b2*b3*c0*c1) -
      2 * ((b0*c1 + c0*b1)*(b2*c3 + c2*b3) + (b0*c2 + c0*b2)*(b1*c3 + c1*b3) +
           (b0*c3 + c0*b3)*(b1*c2 + c1*b2)))) / 64 := by ring

private lemma perm_core_A (x0 x1 x2 : ℝ) :
    let a0 := x0 + x1 + x2; let a1 := x0 - x1 - x2
    let a2 := -x0 + x1 - x2; let a3 := -x0 - x1 + x2
    (1 + a0)*(1 + a1)*(1 - a2)*(1 - a3) + (1 + a0)*(1 + a2)*(1 - a1)*(1 - a3) +
    (1 + a0)*(1 + a3)*(1 - a1)*(1 - a2) + (1 + a1)*(1 + a2)*(1 - a0)*(1 - a3) +
    (1 + a1)*(1 + a3)*(1 - a0)*(1 - a2) + (1 + a2)*(1 + a3)*(1 - a0)*(1 - a1) =
    6 + 4*(x0^2 + x1^2 + x2^2) + 6*(x0^2 + x1^2 + x2^2)^2 -
    24*(x0^2*x1^2 + x0^2*x2^2 + x1^2*x2^2) := by
  intro a0 a1 a2 a3; dsimp only [a0, a1, a2, a3]; ring

private lemma perm_core_row2 (x0 x1 x2 : ℝ) :
    let a0 := x0 + x1 + x2; let a1 := x0 - x1 - x2
    let a2 := -x0 + x1 - x2; let a3 := -x0 - x1 + x2;
    (-2) * (a0*a1 + a0*a2 + a0*a3 + a1*a2 + a1*a3 + a2*a3) = 4 * (x0^2 + x1^2 + x2^2) := by
  intro a0 a1 a2 a3; dsimp only [a0, a1, a2, a3]; ring

private lemma perm_core_row4 (x0 x1 x2 : ℝ) :
    let a0 := x0 + x1 + x2; let a1 := x0 - x1 - x2
    let a2 := -x0 + x1 - x2; let a3 := -x0 - x1 + x2;
    6 * (a0*a1*a2*a3) =
      6*(x0^2 + x1^2 + x2^2)^2 - 24*(x0^2*x1^2 + x0^2*x2^2 + x1^2*x2^2) := by
  intro a0 a1 a2 a3; dsimp only [a0, a1, a2, a3]; ring

private lemma perm_core_pair_prod (x0 x1 x2 y0 y1 y2 : ℝ) :
    let a0 := x0 + x1 + x2; let a1 := x0 - x1 - x2
    let a2 := -x0 + x1 - x2; let a3 := -x0 - x1 + x2
    let b0 := y0 + y1 + y2; let b1 := y0 - y1 - y2
    let b2 := -y0 + y1 - y2; let b3 := -y0 - y1 + y2;
    (-2) * (a0*a1*b2*b3 + a0*a2*b1*b3 + a0*a3*b1*b2 + a1*a2*b0*b3 + a1*a3*b0*b2 + a2*a3*b0*b1) =
    4*(x0^2 + x1^2 + x2^2)*(y0^2 + y1^2 + y2^2) + 8*(x0*y0 + x1*y1 + x2*y2)^2 -
    24*(x0^2*y0^2 + x1^2*y1^2 + x2^2*y2^2) := by
  intro a0 a1 a2 a3 b0 b1 b2 b3
  have ha01 : a0 * a1 = (x0^2 - x1^2 - x2^2) - 2*x1*x2 := by dsimp only [a0, a1]; ring
  have ha23 : a2 * a3 = (x0^2 - x1^2 - x2^2) + 2*x1*x2 := by dsimp only [a2, a3]; ring
  have ha02 : a0 * a2 = (x1^2 - x0^2 - x2^2) - 2*x0*x2 := by dsimp only [a0, a2]; ring
  have ha13 : a1 * a3 = (x1^2 - x0^2 - x2^2) + 2*x0*x2 := by dsimp only [a1, a3]; ring
  have ha03 : a0 * a3 = (x2^2 - x0^2 - x1^2) - 2*x0*x1 := by dsimp only [a0, a3]; ring
  have ha12 : a1 * a2 = (x2^2 - x0^2 - x1^2) + 2*x0*x1 := by dsimp only [a1, a2]; ring
  have hb01 : b0 * b1 = (y0^2 - y1^2 - y2^2) - 2*y1*y2 := by dsimp only [b0, b1]; ring
  have hb23 : b2 * b3 = (y0^2 - y1^2 - y2^2) + 2*y1*y2 := by dsimp only [b2, b3]; ring
  have hb02 : b0 * b2 = (y1^2 - y0^2 - y2^2) - 2*y0*y2 := by dsimp only [b0, b2]; ring
  have hb13 : b1 * b3 = (y1^2 - y0^2 - y2^2) + 2*y0*y2 := by dsimp only [b1, b3]; ring
  have hb03 : b0 * b3 = (y2^2 - y0^2 - y1^2) - 2*y0*y1 := by dsimp only [b0, b3]; ring
  have hb12 : b1 * b2 = (y2^2 - y0^2 - y1^2) + 2*y0*y1 := by dsimp only [b1, b2]; ring
  have h0 : a0*a1*b2*b3 + a2*a3*b0*b1 =
      2*((x0^2 - x1^2 - x2^2)*(y0^2 - y1^2 - y2^2) - 4*x1*x2*y1*y2) := by
    calc a0*a1*b2*b3 + a2*a3*b0*b1 = (a0*a1)*(b2*b3) + (a2*a3)*(b0*b1) := by ring
      _ = _ := by rw [ha01, ha23, hb01, hb23]; ring
  have h1 : a0*a2*b1*b3 + a1*a3*b0*b2 =
      2*((x1^2 - x0^2 - x2^2)*(y1^2 - y0^2 - y2^2) - 4*x0*x2*y0*y2) := by
    calc a0*a2*b1*b3 + a1*a3*b0*b2 = (a0*a2)*(b1*b3) + (a1*a3)*(b0*b2) := by ring
      _ = _ := by rw [ha02, ha13, hb02, hb13]; ring
  have h2 : a0*a3*b1*b2 + a1*a2*b0*b3 =
      2*((x2^2 - x0^2 - x1^2)*(y2^2 - y0^2 - y1^2) - 4*x0*x1*y0*y1) := by
    calc a0*a3*b1*b2 + a1*a2*b0*b3 = (a0*a3)*(b1*b2) + (a1*a2)*(b0*b3) := by ring
      _ = _ := by rw [ha03, ha12, hb03, hb12]; ring
  have hsum : a0*a1*b2*b3 + a0*a2*b1*b3 + a0*a3*b1*b2 + a1*a2*b0*b3 + a1*a3*b0*b2 + a2*a3*b0*b1 =
      (a0*a1*b2*b3 + a2*a3*b0*b1) + (a0*a2*b1*b3 + a1*a3*b0*b2) + (a0*a3*b1*b2 + a1*a2*b0*b3) := by
    ring
  rw [hsum, h0, h1, h2]; ring

private lemma perm_core_C22 (x0 x1 x2 y0 y1 y2 : ℝ) :
    let b0 := x0 + x1 + x2; let b1 := x0 - x1 - x2
    let b2 := -x0 + x1 - x2; let b3 := -x0 - x1 + x2
    let c0 := y0 + y1 + y2; let c1 := y0 - y1 - y2
    let c2 := -y0 + y1 - y2; let c3 := -y0 - y1 + y2
    2 * (b0*b1*c2*c3 + b0*b2*c1*c3 + b0*b3*c1*c2 + b1*b2*c0*c3 + b1*b3*c0*c2 + b2*b3*c0*c1) -
    2 * ((b0*c1 + c0*b1)*(b2*c3 + c2*b3) + (b0*c2 + c0*b2)*(b1*c3 + c1*b3) +
         (b0*c3 + c0*b3)*(b1*c2 + c1*b2)) =
    4*(x0^2 + x1^2 + x2^2)*(y0^2 + y1^2 + y2^2) + 8*(x0*y0 + x1*y1 + x2*y2)^2 -
    24*(x0^2*y0^2 + x1^2*y1^2 + x2^2*y2^2) := by
  intro b0 b1 b2 b3 c0 c1 c2 c3
  have hpp := perm_core_pair_prod x0 x1 x2 y0 y1 y2
  have hp0 : (b0*c1 + c0*b1)*(b2*c3 + c2*b3) =
      4*((x0*y0 - x1*y1 - x2*y2)^2 - (x1*y2 + x2*y1)^2) := by
    have h1 : b0*c1 + c0*b1 = 2*((x0*y0 - x1*y1 - x2*y2) - (x1*y2 + x2*y1)) := by
      dsimp only [b0, b1, c0, c1]; ring
    have h2 : b2*c3 + c2*b3 = 2*((x0*y0 - x1*y1 - x2*y2) + (x1*y2 + x2*y1)) := by
      dsimp only [b2, b3, c2, c3]; ring
    rw [h1, h2]; ring
  have hp1 : (b0*c2 + c0*b2)*(b1*c3 + c1*b3) =
      4*((x1*y1 - x0*y0 - x2*y2)^2 - (x0*y2 + x2*y0)^2) := by
    have h1 : b0*c2 + c0*b2 = 2*((x1*y1 - x0*y0 - x2*y2) - (x0*y2 + x2*y0)) := by
      dsimp only [b0, b2, c0, c2]; ring
    have h2 : b1*c3 + c1*b3 = 2*((x1*y1 - x0*y0 - x2*y2) + (x0*y2 + x2*y0)) := by
      dsimp only [b1, b3, c1, c3]; ring
    rw [h1, h2]; ring
  have hp2 : (b0*c3 + c0*b3)*(b1*c2 + c1*b2) =
      4*((x2*y2 - x0*y0 - x1*y1)^2 - (x0*y1 + x1*y0)^2) := by
    have h1 : b0*c3 + c0*b3 = 2*((x2*y2 - x0*y0 - x1*y1) - (x0*y1 + x1*y0)) := by
      dsimp only [b0, b3, c0, c3]; ring
    have h2 : b1*c2 + c1*b2 = 2*((x2*y2 - x0*y0 - x1*y1) + (x0*y1 + x1*y0)) := by
      dsimp only [b1, b2, c1, c2]; ring
    rw [h1, h2]; ring
  have h1 : 2 * (b0*b1*c2*c3 + b0*b2*c1*c3 + b0*b3*c1*c2 + b1*b2*c0*c3 + b1*b3*c0*c2 + b2*b3*c0*c1) =
      -(4*(x0^2 + x1^2 + x2^2)*(y0^2 + y1^2 + y2^2) + 8*(x0*y0 + x1*y1 + x2*y2)^2 -
        24*(x0^2*y0^2 + x1^2*y1^2 + x2^2*y2^2)) := by
    dsimp only at hpp
    dsimp only [b0, b1, b2, b3, c0, c1, c2, c3]
    linarith only [hpp]
  rw [h1, hp0, hp1, hp2]; ring

private lemma perm_core_B_cross (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ) :
    let a0 := x00 + x01 + x02; let a1 := x00 - x01 - x02
    let a2 := -x00 + x01 - x02; let a3 := -x00 - x01 + x02
    let b0 := x10 + x11 + x12; let b1 := x10 - x11 - x12
    let b2 := -x10 + x11 - x12; let b3 := -x10 - x11 + x12
    let c0 := x20 + x21 + x22; let c1 := x20 - x21 - x22
    let c2 := -x20 + x21 - x22; let c3 := -x20 - x21 + x22
    2 * ((a0 + a1)*(b2*c3 + b3*c2) + (a2 + a3)*(b0*c1 + b1*c0) +
         (a0 + a2)*(b1*c3 + b3*c1) + (a1 + a3)*(b0*c2 + b2*c0) +
         (a0 + a3)*(b1*c2 + b2*c1) + (a1 + a2)*(b0*c3 + b3*c0)) =
      16 * (x00*x11*x22 + x00*x12*x21 + x01*x10*x22 + x01*x12*x20 + x02*x10*x21 + x02*x11*x20) := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  have ha01 : a0 + a1 = 2 * x00 := by dsimp only [a0, a1]; ring
  have ha23 : a2 + a3 = -2 * x00 := by dsimp only [a2, a3]; ring
  have ha02 : a0 + a2 = 2 * x01 := by dsimp only [a0, a2]; ring
  have ha13 : a1 + a3 = -2 * x01 := by dsimp only [a1, a3]; ring
  have ha03 : a0 + a3 = 2 * x02 := by dsimp only [a0, a3]; ring
  have ha12 : a1 + a2 = -2 * x02 := by dsimp only [a1, a2]; ring
  rw [ha01, ha23, ha02, ha13, ha03, ha12]
  have h0 : (b2*c3 + b3*c2) - (b0*c1 + b1*c0) = 4 * (x11*x22 + x12*x21) := by
    dsimp only [b0, b1, b2, b3, c0, c1, c2, c3]; ring
  have h1 : (b1*c3 + b3*c1) - (b0*c2 + b2*c0) = 4 * (x10*x22 + x12*x20) := by
    dsimp only [b0, b1, b2, b3, c0, c1, c2, c3]; ring
  have h2 : (b1*c2 + b2*c1) - (b0*c3 + b3*c0) = 4 * (x10*x21 + x11*x20) := by
    dsimp only [b0, b1, b2, b3, c0, c1, c2, c3]; ring
  calc 2 * (2 * x00 * (b2*c3 + b3*c2) + -2 * x00 * (b0*c1 + b1*c0) +
            2 * x01 * (b1*c3 + b3*c1) + -2 * x01 * (b0*c2 + b2*c0) +
            2 * x02 * (b1*c2 + b2*c1) + -2 * x02 * (b0*c3 + b3*c0))
      = 4 * x00 * ((b2*c3 + b3*c2) - (b0*c1 + b1*c0)) +
        4 * x01 * ((b1*c3 + b3*c1) - (b0*c2 + b2*c0)) +
        4 * x02 * ((b1*c2 + b2*c1) - (b0*c3 + b3*c0)) := by ring
    _ = 4 * x00 * (4 * (x11*x22 + x12*x21)) +
        4 * x01 * (4 * (x10*x22 + x12*x20)) +
        4 * x02 * (4 * (x10*x21 + x11*x20)) := by rw [h0, h1, h2]
    _ = _ := by ring

private lemma perm_group24 (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : ℝ) :
    m00*m11*m22*m33 + m00*m11*m23*m32 + m00*m12*m21*m33 + m00*m12*m23*m31 +
    m00*m13*m21*m32 + m00*m13*m22*m31 + m01*m10*m22*m33 + m01*m10*m23*m32 +
    m01*m12*m20*m33 + m01*m12*m23*m30 + m01*m13*m20*m32 + m01*m13*m22*m30 +
    m02*m10*m21*m33 + m02*m10*m23*m31 + m02*m11*m20*m33 + m02*m11*m23*m30 +
    m02*m13*m20*m31 + m02*m13*m21*m30 + m03*m10*m21*m32 + m03*m10*m22*m31 +
    m03*m11*m20*m32 + m03*m11*m22*m30 + m03*m12*m20*m31 + m03*m12*m21*m30 =
    (m00*m11 + m01*m10) * (m22*m33 + m23*m32) +
    (m00*m12 + m02*m10) * (m21*m33 + m23*m31) +
    (m00*m13 + m03*m10) * (m21*m32 + m22*m31) +
    (m01*m12 + m02*m11) * (m20*m33 + m23*m30) +
    (m01*m13 + m03*m11) * (m20*m32 + m22*m30) +
    (m02*m13 + m03*m12) * (m20*m31 + m21*m30) := by ring

private lemma perm_pair_pos (u0 u1 v0 v1 : ℝ) :
    ((1 + u0 + v0) / 4) * ((1 + u1 - v1) / 4) + ((1 + u1 + v1) / 4) * ((1 + u0 - v0) / 4) =
      ((1 + u0)*(1 + u1) - v0*v1) / 8 := by ring

private lemma perm_pair_neg (u0 u1 v0 v1 : ℝ) :
    ((1 - u0 + v0) / 4) * ((1 - u1 - v1) / 4) + ((1 - u1 + v1) / 4) * ((1 - u0 - v0) / 4) =
      ((1 - u0)*(1 - u1) - v0*v1) / 8 := by ring

/-- Step 1 of `perm_H4_blockDiag1_core`: pair-group the 24 permanent terms into 6 Walsh row products. -/
private lemma perm_H4_blockDiag1_to_abc (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ) :
    let m00 := (1 + x00 + x01 + x02 + x10 + x11 + x12 + x20 + x21 + x22) / 4
    let m01 := (1 + x00 - x01 - x02 + x10 - x11 - x12 + x20 - x21 - x22) / 4
    let m02 := (1 - x00 + x01 - x02 - x10 + x11 - x12 - x20 + x21 - x22) / 4
    let m03 := (1 - x00 - x01 + x02 - x10 - x11 + x12 - x20 - x21 + x22) / 4
    let m10 := (1 + x00 + x01 + x02 - x10 - x11 - x12 - x20 - x21 - x22) / 4
    let m11 := (1 + x00 - x01 - x02 - x10 + x11 + x12 - x20 + x21 + x22) / 4
    let m12 := (1 - x00 + x01 - x02 + x10 - x11 + x12 + x20 - x21 + x22) / 4
    let m13 := (1 - x00 - x01 + x02 + x10 + x11 - x12 + x20 + x21 - x22) / 4
    let m20 := (1 - x00 - x01 - x02 + x10 + x11 + x12 - x20 - x21 - x22) / 4
    let m21 := (1 - x00 + x01 + x02 + x10 - x11 - x12 - x20 + x21 + x22) / 4
    let m22 := (1 + x00 - x01 + x02 - x10 + x11 - x12 + x20 - x21 + x22) / 4
    let m23 := (1 + x00 + x01 - x02 - x10 - x11 + x12 + x20 + x21 - x22) / 4
    let m30 := (1 - x00 - x01 - x02 - x10 - x11 - x12 + x20 + x21 + x22) / 4
    let m31 := (1 - x00 + x01 + x02 - x10 + x11 + x12 + x20 - x21 - x22) / 4
    let m32 := (1 + x00 - x01 + x02 + x10 - x11 + x12 - x20 + x21 - x22) / 4
    let m33 := (1 + x00 + x01 - x02 + x10 + x11 - x12 - x20 - x21 + x22) / 4
    let a0 := x00 + x01 + x02; let a1 := x00 - x01 - x02
    let a2 := -x00 + x01 - x02; let a3 := -x00 - x01 + x02
    let b0 := x10 + x11 + x12; let b1 := x10 - x11 - x12
    let b2 := -x10 + x11 - x12; let b3 := -x10 - x11 + x12
    let c0 := x20 + x21 + x22; let c1 := x20 - x21 - x22
    let c2 := -x20 + x21 - x22; let c3 := -x20 - x21 + x22
    m00*m11*m22*m33 + m00*m11*m23*m32 + m00*m12*m21*m33 + m00*m12*m23*m31 +
    m00*m13*m21*m32 + m00*m13*m22*m31 + m01*m10*m22*m33 + m01*m10*m23*m32 +
    m01*m12*m20*m33 + m01*m12*m23*m30 + m01*m13*m20*m32 + m01*m13*m22*m30 +
    m02*m10*m21*m33 + m02*m10*m23*m31 + m02*m11*m20*m33 + m02*m11*m23*m30 +
    m02*m13*m20*m31 + m02*m13*m21*m30 + m03*m10*m21*m32 + m03*m10*m22*m31 +
    m03*m11*m20*m32 + m03*m11*m22*m30 + m03*m12*m20*m31 + m03*m12*m21*m30 =
      (((1 + a0)*(1 + a1) - (b0 + c0)*(b1 + c1)) / 8) * (((1 - a2)*(1 - a3) - (b2 - c2)*(b3 - c3)) / 8) +
      (((1 + a0)*(1 + a2) - (b0 + c0)*(b2 + c2)) / 8) * (((1 - a1)*(1 - a3) - (b1 - c1)*(b3 - c3)) / 8) +
      (((1 + a0)*(1 + a3) - (b0 + c0)*(b3 + c3)) / 8) * (((1 - a1)*(1 - a2) - (b1 - c1)*(b2 - c2)) / 8) +
      (((1 + a1)*(1 + a2) - (b1 + c1)*(b2 + c2)) / 8) * (((1 - a0)*(1 - a3) - (b0 - c0)*(b3 - c3)) / 8) +
      (((1 + a1)*(1 + a3) - (b1 + c1)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a2) - (b0 - c0)*(b2 - c2)) / 8) +
      (((1 + a2)*(1 + a3) - (b2 + c2)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a1) - (b0 - c0)*(b1 - c1)) / 8) := by
  intro m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
    a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  rw [perm_group24 m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33]
  have hm00 : m00 = (1 + a0 + (b0 + c0)) / 4 := by dsimp only [m00, a0, b0, c0]; ring
  have hm01 : m01 = (1 + a1 + (b1 + c1)) / 4 := by dsimp only [m01, a1, b1, c1]; ring
  have hm02 : m02 = (1 + a2 + (b2 + c2)) / 4 := by dsimp only [m02, a2, b2, c2]; ring
  have hm03 : m03 = (1 + a3 + (b3 + c3)) / 4 := by dsimp only [m03, a3, b3, c3]; ring
  have hm10 : m10 = (1 + a0 - (b0 + c0)) / 4 := by dsimp only [m10, a0, b0, c0]; ring
  have hm11 : m11 = (1 + a1 - (b1 + c1)) / 4 := by dsimp only [m11, a1, b1, c1]; ring
  have hm12 : m12 = (1 + a2 - (b2 + c2)) / 4 := by dsimp only [m12, a2, b2, c2]; ring
  have hm13 : m13 = (1 + a3 - (b3 + c3)) / 4 := by dsimp only [m13, a3, b3, c3]; ring
  have hm20 : m20 = (1 - a0 + (b0 - c0)) / 4 := by dsimp only [m20, a0, b0, c0]; ring
  have hm21 : m21 = (1 - a1 + (b1 - c1)) / 4 := by dsimp only [m21, a1, b1, c1]; ring
  have hm22 : m22 = (1 - a2 + (b2 - c2)) / 4 := by dsimp only [m22, a2, b2, c2]; ring
  have hm23 : m23 = (1 - a3 + (b3 - c3)) / 4 := by dsimp only [m23, a3, b3, c3]; ring
  have hm30 : m30 = (1 - a0 - (b0 - c0)) / 4 := by dsimp only [m30, a0, b0, c0]; ring
  have hm31 : m31 = (1 - a1 - (b1 - c1)) / 4 := by dsimp only [m31, a1, b1, c1]; ring
  have hm32 : m32 = (1 - a2 - (b2 - c2)) / 4 := by dsimp only [m32, a2, b2, c2]; ring
  have hm33 : m33 = (1 - a3 - (b3 - c3)) / 4 := by dsimp only [m33, a3, b3, c3]; ring
  rw [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13,
      hm20, hm21, hm22, hm23, hm30, hm31, hm32, hm33]
  simp only [perm_pair_pos, perm_pair_neg]

/-- Step 2 of `perm_H4_blockDiag1_core`: evaluate the 6 Walsh row products via the tiny pieces. -/
private lemma perm_H4_blockDiag1_from_abc (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ) :
    let a0 := x00 + x01 + x02; let a1 := x00 - x01 - x02
    let a2 := -x00 + x01 - x02; let a3 := -x00 - x01 + x02
    let b0 := x10 + x11 + x12; let b1 := x10 - x11 - x12
    let b2 := -x10 + x11 - x12; let b3 := -x10 - x11 + x12
    let c0 := x20 + x21 + x22; let c1 := x20 - x21 - x22
    let c2 := -x20 + x21 - x22; let c3 := -x20 - x21 + x22
    let s := x00^2 + x01^2 + x02^2 + x10^2 + x11^2 + x12^2 + x20^2 + x21^2 + x22^2
    let u := (x00^2 + x01^2 + x02^2)^2 + (x10^2 + x11^2 + x12^2)^2 + (x20^2 + x21^2 + x22^2)^2 +
             2 * ((x00*x10 + x01*x11 + x02*x12)^2 + (x00*x20 + x01*x21 + x02*x22)^2 +
                  (x10*x20 + x11*x21 + x12*x22)^2)
    let perX := x00*x11*x22 + x00*x12*x21 + x01*x10*x22 + x01*x12*x20 + x02*x10*x21 + x02*x11*x20
    let Q := (x00^2*x01^2 + x00^2*x02^2 + x01^2*x02^2) +
             (x10^2*x11^2 + x10^2*x12^2 + x11^2*x12^2) +
             (x20^2*x21^2 + x20^2*x22^2 + x21^2*x22^2) +
             (x00^2*x10^2 + x00^2*x20^2 + x10^2*x20^2) +
             (x01^2*x11^2 + x01^2*x21^2 + x11^2*x21^2) +
             (x02^2*x12^2 + x02^2*x22^2 + x12^2*x22^2)
    (((1 + a0)*(1 + a1) - (b0 + c0)*(b1 + c1)) / 8) * (((1 - a2)*(1 - a3) - (b2 - c2)*(b3 - c3)) / 8) +
    (((1 + a0)*(1 + a2) - (b0 + c0)*(b2 + c2)) / 8) * (((1 - a1)*(1 - a3) - (b1 - c1)*(b3 - c3)) / 8) +
    (((1 + a0)*(1 + a3) - (b0 + c0)*(b3 + c3)) / 8) * (((1 - a1)*(1 - a2) - (b1 - c1)*(b2 - c2)) / 8) +
    (((1 + a1)*(1 + a2) - (b1 + c1)*(b2 + c2)) / 8) * (((1 - a0)*(1 - a3) - (b0 - c0)*(b3 - c3)) / 8) +
    (((1 + a1)*(1 + a3) - (b1 + c1)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a2) - (b0 - c0)*(b2 - c2)) / 8) +
    (((1 + a2)*(1 + a3) - (b2 + c2)*(b3 + c3)) / 8) * (((1 - a0)*(1 - a1) - (b0 - c0)*(b1 - c1)) / 8) =
      3 / 32 + s / 16 + perX / 4 + s^2 / 32 + u / 16 - 3 / 8 * Q := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 s u perX Q
  rw [perm_core_split a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3]
  set r0 := x00^2 + x01^2 + x02^2
  set r1 := x10^2 + x11^2 + x12^2
  set r2 := x20^2 + x21^2 + x22^2
  set d01 := x00*x10 + x01*x11 + x02*x12
  set d02 := x00*x20 + x01*x21 + x02*x22
  set d12 := x10*x20 + x11*x21 + x12*x22
  set q0 := x00^2*x01^2 + x00^2*x02^2 + x01^2*x02^2
  set q1 := x10^2*x11^2 + x10^2*x12^2 + x11^2*x12^2
  set q2 := x20^2*x21^2 + x20^2*x22^2 + x21^2*x22^2
  set c01 := x00^2*x10^2 + x01^2*x11^2 + x02^2*x12^2
  set c02 := x00^2*x20^2 + x01^2*x21^2 + x02^2*x22^2
  set c12 := x10^2*x20^2 + x11^2*x21^2 + x12^2*x22^2
  have hA : (1 + a0)*(1 + a1)*(1 - a2)*(1 - a3) + (1 + a0)*(1 + a2)*(1 - a1)*(1 - a3) +
      (1 + a0)*(1 + a3)*(1 - a1)*(1 - a2) + (1 + a1)*(1 + a2)*(1 - a0)*(1 - a3) +
      (1 + a1)*(1 + a3)*(1 - a0)*(1 - a2) + (1 + a2)*(1 + a3)*(1 - a0)*(1 - a1) =
      6 + 4*r0 + 6*r0^2 - 24*q0 := perm_core_A x00 x01 x02
  have hB0 : (-2) * (b0*b1 + b0*b2 + b0*b3 + b1*b2 + b1*b3 + b2*b3) = 4*r1 :=
    perm_core_row2 x10 x11 x12
  have hC0 : (-2) * (c0*c1 + c0*c2 + c0*c3 + c1*c2 + c1*c3 + c2*c3) = 4*r2 :=
    perm_core_row2 x20 x21 x22
  have hAB : (-2) * (a0*a1*b2*b3 + a0*a2*b1*b3 + a0*a3*b1*b2 + a1*a2*b0*b3 + a1*a3*b0*b2 + a2*a3*b0*b1) =
      4*r0*r1 + 8*d01^2 - 24*c01 := perm_core_pair_prod x00 x01 x02 x10 x11 x12
  have hAC : (-2) * (a0*a1*c2*c3 + a0*a2*c1*c3 + a0*a3*c1*c2 + a1*a2*c0*c3 + a1*a3*c0*c2 + a2*a3*c0*c1) =
      4*r0*r2 + 8*d02^2 - 24*c02 := perm_core_pair_prod x00 x01 x02 x20 x21 x22
  have hBx : 2 * ((a0 + a1)*(b2*c3 + b3*c2) + (a2 + a3)*(b0*c1 + b1*c0) +
      (a0 + a2)*(b1*c3 + b3*c1) + (a1 + a3)*(b0*c2 + b2*c0) +
      (a0 + a3)*(b1*c2 + b2*c1) + (a1 + a2)*(b0*c3 + b3*c0)) = 16*perX :=
    perm_core_B_cross x00 x01 x02 x10 x11 x12 x20 x21 x22
  have hB4 : 6 * (b0*b1*b2*b3) = 6*r1^2 - 24*q1 := perm_core_row4 x10 x11 x12
  have hC4 : 6 * (c0*c1*c2*c3) = 6*r2^2 - 24*q2 := perm_core_row4 x20 x21 x22
  have hBC : 2 * (b0*b1*c2*c3 + b0*b2*c1*c3 + b0*b3*c1*c2 + b1*b2*c0*c3 + b1*b3*c0*c2 + b2*b3*c0*c1) -
      2 * ((b0*c1 + c0*b1)*(b2*c3 + c2*b3) + (b0*c2 + c0*b2)*(b1*c3 + c1*b3) +
           (b0*c3 + c0*b3)*(b1*c2 + c1*b2)) = 4*r1*r2 + 8*d12^2 - 24*c12 :=
    perm_core_C22 x10 x11 x12 x20 x21 x22
  have hs_def : s = r0 + r1 + r2 := by dsimp only [s, r0, r1, r2]; ring
  have hu_def : u = r0^2 + r1^2 + r2^2 + 2*(d01^2 + d02^2 + d12^2) := rfl
  have hQ_def : Q = q0 + q1 + q2 + c01 + c02 + c12 := by
    dsimp only [Q, q0, q1, q2, c01, c02, c12]; ring
  rw [hA, hB0, hC0, hAB, hAC, hBx, hB4, hC4, hBC, hs_def, hu_def, hQ_def]
  ring

/-- Helper assembling the exact 24-term permanent polynomial identity from the tiny factored pieces. -/
private lemma perm_H4_blockDiag1_core (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ) :
    let m00 := (1 + x00 + x01 + x02 + x10 + x11 + x12 + x20 + x21 + x22) / 4
    let m01 := (1 + x00 - x01 - x02 + x10 - x11 - x12 + x20 - x21 - x22) / 4
    let m02 := (1 - x00 + x01 - x02 - x10 + x11 - x12 - x20 + x21 - x22) / 4
    let m03 := (1 - x00 - x01 + x02 - x10 - x11 + x12 - x20 - x21 + x22) / 4
    let m10 := (1 + x00 + x01 + x02 - x10 - x11 - x12 - x20 - x21 - x22) / 4
    let m11 := (1 + x00 - x01 - x02 - x10 + x11 + x12 - x20 + x21 + x22) / 4
    let m12 := (1 - x00 + x01 - x02 + x10 - x11 + x12 + x20 - x21 + x22) / 4
    let m13 := (1 - x00 - x01 + x02 + x10 + x11 - x12 + x20 + x21 - x22) / 4
    let m20 := (1 - x00 - x01 - x02 + x10 + x11 + x12 - x20 - x21 - x22) / 4
    let m21 := (1 - x00 + x01 + x02 + x10 - x11 - x12 - x20 + x21 + x22) / 4
    let m22 := (1 + x00 - x01 + x02 - x10 + x11 - x12 + x20 - x21 + x22) / 4
    let m23 := (1 + x00 + x01 - x02 - x10 - x11 + x12 + x20 + x21 - x22) / 4
    let m30 := (1 - x00 - x01 - x02 - x10 - x11 - x12 + x20 + x21 + x22) / 4
    let m31 := (1 - x00 + x01 + x02 - x10 + x11 + x12 + x20 - x21 - x22) / 4
    let m32 := (1 + x00 - x01 + x02 + x10 - x11 + x12 - x20 + x21 - x22) / 4
    let m33 := (1 + x00 + x01 - x02 + x10 + x11 - x12 - x20 - x21 + x22) / 4
    let s := x00^2 + x01^2 + x02^2 + x10^2 + x11^2 + x12^2 + x20^2 + x21^2 + x22^2
    let u := (x00^2 + x01^2 + x02^2)^2 + (x10^2 + x11^2 + x12^2)^2 + (x20^2 + x21^2 + x22^2)^2 +
             2 * ((x00*x10 + x01*x11 + x02*x12)^2 + (x00*x20 + x01*x21 + x02*x22)^2 +
                  (x10*x20 + x11*x21 + x12*x22)^2)
    let perX := x00*x11*x22 + x00*x12*x21 + x01*x10*x22 + x01*x12*x20 + x02*x10*x21 + x02*x11*x20
    let Q := (x00^2*x01^2 + x00^2*x02^2 + x01^2*x02^2) +
             (x10^2*x11^2 + x10^2*x12^2 + x11^2*x12^2) +
             (x20^2*x21^2 + x20^2*x22^2 + x21^2*x22^2) +
             (x00^2*x10^2 + x00^2*x20^2 + x10^2*x20^2) +
             (x01^2*x11^2 + x01^2*x21^2 + x11^2*x21^2) +
             (x02^2*x12^2 + x02^2*x22^2 + x12^2*x22^2)
    m00*m11*m22*m33 + m00*m11*m23*m32 + m00*m12*m21*m33 + m00*m12*m23*m31 +
    m00*m13*m21*m32 + m00*m13*m22*m31 + m01*m10*m22*m33 + m01*m10*m23*m32 +
    m01*m12*m20*m33 + m01*m12*m23*m30 + m01*m13*m20*m32 + m01*m13*m22*m30 +
    m02*m10*m21*m33 + m02*m10*m23*m31 + m02*m11*m20*m33 + m02*m11*m23*m30 +
    m02*m13*m20*m31 + m02*m13*m21*m30 + m03*m10*m21*m32 + m03*m10*m22*m31 +
    m03*m11*m20*m32 + m03*m11*m22*m30 + m03*m12*m20*m31 + m03*m12*m21*m30 =
      3 / 32 + s / 16 + perX / 4 + s^2 / 32 + u / 16 - 3 / 8 * Q :=
  (perm_H4_blockDiag1_to_abc x00 x01 x02 x10 x11 x12 x20 x21 x22).trans
    (perm_H4_blockDiag1_from_abc x00 x01 x02 x10 x11 x12 x20 x21 x22)

/-- Exact degree-4 permanent polynomial identity (Lemma L2). -/
lemma perm_H4_blockDiag1 (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (H4 * blockDiag1 X * H4).permanent =
      3 / 32 + (1 / 16) * frobNormSq X + (1 / 4) * X.permanent +
      (1 / 32) * (frobNormSq X) ^ 2 + (1 / 16) * frobNormSq (X * Xᵀ) -
      (3 / 8) * Qmat X := by
  rw [permanent_fin4, permanent_fin3]
  simp_rw [H4_blockDiag1_apply]
  have h00 : 1 / 4 + walshE X 0 0 = (1 + X 0 0 + X 0 1 + X 0 2 + X 1 0 + X 1 1 + X 1 2 + X 2 0 + X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h01 : 1 / 4 + walshE X 0 1 = (1 + X 0 0 - X 0 1 - X 0 2 + X 1 0 - X 1 1 - X 1 2 + X 2 0 - X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h02 : 1 / 4 + walshE X 0 2 = (1 - X 0 0 + X 0 1 - X 0 2 - X 1 0 + X 1 1 - X 1 2 - X 2 0 + X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h03 : 1 / 4 + walshE X 0 3 = (1 - X 0 0 - X 0 1 + X 0 2 - X 1 0 - X 1 1 + X 1 2 - X 2 0 - X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h10 : 1 / 4 + walshE X 1 0 = (1 + X 0 0 + X 0 1 + X 0 2 - X 1 0 - X 1 1 - X 1 2 - X 2 0 - X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h11 : 1 / 4 + walshE X 1 1 = (1 + X 0 0 - X 0 1 - X 0 2 - X 1 0 + X 1 1 + X 1 2 - X 2 0 + X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h12 : 1 / 4 + walshE X 1 2 = (1 - X 0 0 + X 0 1 - X 0 2 + X 1 0 - X 1 1 + X 1 2 + X 2 0 - X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h13 : 1 / 4 + walshE X 1 3 = (1 - X 0 0 - X 0 1 + X 0 2 + X 1 0 + X 1 1 - X 1 2 + X 2 0 + X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h20 : 1 / 4 + walshE X 2 0 = (1 - X 0 0 - X 0 1 - X 0 2 + X 1 0 + X 1 1 + X 1 2 - X 2 0 - X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h21 : 1 / 4 + walshE X 2 1 = (1 - X 0 0 + X 0 1 + X 0 2 + X 1 0 - X 1 1 - X 1 2 - X 2 0 + X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h22 : 1 / 4 + walshE X 2 2 = (1 + X 0 0 - X 0 1 + X 0 2 - X 1 0 + X 1 1 - X 1 2 + X 2 0 - X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h23 : 1 / 4 + walshE X 2 3 = (1 + X 0 0 + X 0 1 - X 0 2 - X 1 0 - X 1 1 + X 1 2 + X 2 0 + X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h30 : 1 / 4 + walshE X 3 0 = (1 - X 0 0 - X 0 1 - X 0 2 - X 1 0 - X 1 1 - X 1 2 + X 2 0 + X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  have h31 : 1 / 4 + walshE X 3 1 = (1 - X 0 0 + X 0 1 + X 0 2 - X 1 0 + X 1 1 + X 1 2 + X 2 0 - X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h32 : 1 / 4 + walshE X 3 2 = (1 + X 0 0 - X 0 1 + X 0 2 + X 1 0 - X 1 1 + X 1 2 - X 2 0 + X 2 1 - X 2 2) / 4 := by simp [walshE]; ring
  have h33 : 1 / 4 + walshE X 3 3 = (1 + X 0 0 + X 0 1 - X 0 2 + X 1 0 + X 1 1 - X 1 2 - X 2 0 - X 2 1 + X 2 2) / 4 := by simp [walshE]; ring
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  have hcore := perm_H4_blockDiag1_core (X 0 0) (X 0 1) (X 0 2)
    (X 1 0) (X 1 1) (X 1 2) (X 2 0) (X 2 1) (X 2 2)
  dsimp only at hcore
  rw [hcore]
  simp only [frobNormSq, Qmat, Qrow, Qcol, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  ring

/-- Exact cubic identity (Lemma L2): `(1/4) * per(X) = (1/6) * ∑_{i,j} E_{ij}^3`. -/
lemma perm3_eq_sum_cubes (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 4 : ℝ) * X.permanent =
      (1 / 6) * ∑ i : Fin 4, ∑ j : Fin 4, ((H4 * blockDiag0 X * H4) i j) ^ 3 := by
  rw [permanent_fin3]
  simp_rw [H4_blockDiag0_apply]
  simp only [Fin.sum_univ_four]
  set a0 := X 0 0 + X 0 1 + X 0 2; set a1 := X 0 0 - X 0 1 - X 0 2
  set a2 := -X 0 0 + X 0 1 - X 0 2; set a3 := -X 0 0 - X 0 1 + X 0 2
  set b0 := X 1 0 + X 1 1 + X 1 2; set b1 := X 1 0 - X 1 1 - X 1 2
  set b2 := -X 1 0 + X 1 1 - X 1 2; set b3 := -X 1 0 - X 1 1 + X 1 2
  set c0 := X 2 0 + X 2 1 + X 2 2; set c1 := X 2 0 - X 2 1 - X 2 2
  set c2 := -X 2 0 + X 2 1 - X 2 2; set c3 := -X 2 0 - X 2 1 + X 2 2
  have hcol : ∀ (a b c : ℝ),
      ((a + b + c) / 4)^3 + ((a - b - c) / 4)^3 + ((-a + b - c) / 4)^3 + ((-a - b + c) / 4)^3 =
      3 / 8 * (a * b * c) := fun a b c => by ring
  have he :
      walshE X 0 0 ^ 3 + walshE X 1 0 ^ 3 + walshE X 2 0 ^ 3 + walshE X 3 0 ^ 3 = 3 / 8 * (a0 * b0 * c0) ∧
      walshE X 0 1 ^ 3 + walshE X 1 1 ^ 3 + walshE X 2 1 ^ 3 + walshE X 3 1 ^ 3 = 3 / 8 * (a1 * b1 * c1) ∧
      walshE X 0 2 ^ 3 + walshE X 1 2 ^ 3 + walshE X 2 2 ^ 3 + walshE X 3 2 ^ 3 = 3 / 8 * (a2 * b2 * c2) ∧
      walshE X 0 3 ^ 3 + walshE X 1 3 ^ 3 + walshE X 2 3 ^ 3 + walshE X 3 3 ^ 3 = 3 / 8 * (a3 * b3 * c3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
      convert hcol a0 b0 c0 using 1; dsimp only [a0, b0, c0]; ring
    · simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
      convert hcol a1 b1 c1 using 1; dsimp only [a1, b1, c1]; ring
    · simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
      convert hcol a2 b2 c2 using 1; dsimp only [a2, b2, c2]; ring
    · simp only [walshE, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
      convert hcol a3 b3 c3 using 1; dsimp only [a3, b3, c3]; ring
  have hprod : a0 * b0 * c0 + a1 * b1 * c1 + a2 * b2 * c2 + a3 * b3 * c3 =
      4 * (X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
           X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0 +
           X 0 2 * X 1 0 * X 2 1 + X 0 2 * X 1 1 * X 2 0) := by
    dsimp only [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3]; ring
  linarith [he.1, he.2.1, he.2.2.1, he.2.2.2, hprod]

/-- Exact row-squared-norm fourth-moment identity:
`∑_i (∑_j A_{ij}^2)^2 = (1 + s)^2 / 4 + K / 2`. -/
lemma sum_row_sq_sq_eq (X : Matrix (Fin 3) (Fin 3) ℝ) :
    let M := H4 * blockDiag1 X * H4
    let Z := X * Xᵀ
    ∑ i : Fin 4, (∑ j : Fin 4, (M i j) ^ 2) ^ 2 =
      (1 + frobNormSq X) ^ 2 / 4 + ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2) := by
  intro M Z
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, (M i j) ^ 2 =
      (1 + frobNormSq X) / 4 +
      (if i = 0 ∨ i = 3 then (1 / 2 : ℝ) else -1 / 2) * Z 0 1 +
      (if i = 0 ∨ i = 2 then (1 / 2 : ℝ) else -1 / 2) * Z 0 2 +
      (if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else -1 / 2) * Z 1 2 := by
    intro i
    have hM : ∀ j : Fin 4, M i j = 1 / 4 + walshE X i j := fun j => H4_blockDiag1_apply X i j
    simp_rw [hM]
    fin_cases i <;>
      simp [Fin.sum_univ_four, walshE, frobNormSq, Z, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  simp_rw [hrow]
  simp only [Fin.sum_univ_four, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
  ring

/-! ## Section 4: Spectral & PSD Properties of `Z = Y * Yᵀ` -/

lemma norm_sq_transpose_mulVec_le {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (w : Fin 4 → ℝ) :
    ∑ j : Fin 4, (∑ i : Fin 4, A i j * w i) ^ 2 ≤ ∑ i : Fin 4, (w i) ^ 2 := by
  have hcs : ∀ j : Fin 4, (∑ i : Fin 4, A i j * w i) ^ 2 ≤ ∑ i : Fin 4, A i j * (w i) ^ 2 := by
    intro j
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun i => Real.sqrt (A i j)) (fun i => Real.sqrt (A i j) * w i)
    have hL : (∑ i : Fin 4, Real.sqrt (A i j) * (Real.sqrt (A i j) * w i)) =
        ∑ i : Fin 4, A i j * w i :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hA.nonneg i j)]
    have hR1 : (∑ i : Fin 4, (Real.sqrt (A i j)) ^ 2) = 1 := by
      have : (∑ i : Fin 4, (Real.sqrt (A i j)) ^ 2) = ∑ i : Fin 4, A i j :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hA.nonneg i j)
      rw [this, hA.col_sum j]
    have hR2 : (∑ i : Fin 4, (Real.sqrt (A i j) * w i) ^ 2) = ∑ i : Fin 4, A i j * (w i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hA.nonneg i j)]
    rw [hL, hR1, hR2, one_mul] at h1
    exact h1
  calc ∑ j : Fin 4, (∑ i : Fin 4, A i j * w i) ^ 2
      ≤ ∑ j : Fin 4, ∑ i : Fin 4, A i j * (w i) ^ 2 := Finset.sum_le_sum fun j _ => hcs j
    _ = ∑ i : Fin 4, ∑ j : Fin 4, A i j * (w i) ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin 4, (∑ j : Fin 4, A i j) * (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin 4, (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hA.row_sum i, one_mul]

lemma walshZ_quad_bounds {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((walshBlock A * (walshBlock A)ᵀ) *ᵥ v) ∧
    dotProduct v ((walshBlock A * (walshBlock A)ᵀ) *ᵥ v) ≤ dotProduct v v := by
  set Y := walshBlock A
  have hlo : dotProduct v ((Y * Yᵀ) *ᵥ v) = ∑ j : Fin 3, (∑ i : Fin 3, Y i j * v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  refine ⟨by rw [hlo]; positivity, ?_⟩
  let u : Fin 4 → ℝ := fun i =>
    if i = 1 then v 0 else if i = 2 then v 1 else if i = 3 then v 2 else 0
  let w : Fin 4 → ℝ := H4 *ᵥ u
  have hw_vals :
      w 0 = (v 0 + v 1 + v 2) / 2 ∧
      w 1 = (v 0 - v 1 - v 2) / 2 ∧
      w 2 = (-v 0 + v 1 - v 2) / 2 ∧
      w 3 = (-v 0 - v 1 + v 2) / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [w, u, Matrix.mulVec, dotProduct, Fin.sum_univ_four, H4] <;> ring
  have hw_norm : ∑ i : Fin 4, (w i) ^ 2 = dotProduct v v := by
    simp only [Fin.sum_univ_four, dotProduct, Fin.sum_univ_three, hw_vals.1, hw_vals.2.1,
      hw_vals.2.2.1, hw_vals.2.2.2]
    ring
  have hAw_col : ∀ j : Fin 4,
      ∑ i : Fin 4, A i j * w i =
      ((if j = 0 ∨ j = 1 then (1 : ℝ) else -1) * (Y 0 0 * v 0 + Y 1 0 * v 1 + Y 2 0 * v 2) +
       (if j = 0 ∨ j = 2 then (1 : ℝ) else -1) * (Y 0 1 * v 0 + Y 1 1 * v 1 + Y 2 1 * v 2) +
       (if j = 0 ∨ j = 3 then (1 : ℝ) else -1) * (Y 0 2 * v 0 + Y 1 2 * v 1 + Y 2 2 * v 2)) / 2 := by
    intro j
    have hAeq : ∀ i : Fin 4, A i j = 1 / 4 + walshE Y i j := fun i => by
      rw [← H4_blockDiag1_apply Y i j, ← A_eq_H4_blockDiag1 hA]
    simp_rw [hAeq]
    fin_cases j <;>
      simp only [Fin.sum_univ_four, walshE, hw_vals.1, hw_vals.2.1, hw_vals.2.2.1,
        hw_vals.2.2.2, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] <;> ring
  have hAw : ∑ j : Fin 4, (∑ i : Fin 4, A i j * w i) ^ 2 =
      ∑ j : Fin 3, (∑ i : Fin 3, Y i j * v i) ^ 2 := by
    simp_rw [hAw_col]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.reduceEq, or_self, or_true, true_or,
      ↓reduceIte]
    ring
  rw [hlo, ← hAw, ← hw_norm]
  exact norm_sq_transpose_mulVec_le hA w

lemma walshZ_minor_bounds {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (i j : Fin 3) (hij : i ≠ j) :
    let Z := walshBlock A * (walshBlock A)ᵀ
    (Z i j) ^ 2 ≤ Z i i * Z j j ∧ (Z i j) ^ 2 ≤ (1 - Z i i) * (1 - Z j j) := by
  intro Z
  have hsym : Z j i = Z i j := by
    simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hquad : ∀ α β : ℝ,
      0 ≤ α ^ 2 * Z i i + 2 * α * β * Z i j + β ^ 2 * Z j j ∧
      α ^ 2 * Z i i + 2 * α * β * Z i j + β ^ 2 * Z j j ≤ α ^ 2 + β ^ 2 := by
    intro α β
    let v : Fin 3 → ℝ := fun k => if k = i then α else if k = j then β else 0
    have h := walshZ_quad_bounds hA v
    have h1 : dotProduct v (Z *ᵥ v) = α ^ 2 * Z i i + 2 * α * β * Z i j + β ^ 2 * Z j j := by
      fin_cases i <;> fin_cases j <;> simp_all [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three] <;>
        ring
    have h2 : dotProduct v v = α ^ 2 + β ^ 2 := by
      fin_cases i <;> fin_cases j <;> simp_all [v, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h1, h2] at h; exact h
  have hii0 : 0 ≤ Z i i := by have := (hquad 1 0).1; linarith
  have hii1 : Z i i ≤ 1 := by have := (hquad 1 0).2; linarith
  constructor
  · by_cases hi : Z i i = 0
    · have ht : ∀ t : ℝ, 0 ≤ 2 * t * Z i j + Z j j := fun t => by
        have := (hquad t 1).1; rw [hi] at this; linarith
      have hzij : Z i j = 0 := by
        by_contra hne
        have := ht (-(Z j j + 1) / (2 * Z i j))
        have hmul : 2 * (-(Z j j + 1) / (2 * Z i j)) * Z i j = -(Z j j + 1) := by field_simp [hne]
        linarith
      rw [hzij, hi]; norm_num
    · have := (hquad (-Z i j) (Z i i)).1
      have hpos : 0 < Z i i := lt_of_le_of_ne hii0 (Ne.symm hi)
      nlinarith
  · by_cases hi : 1 - Z i i = 0
    · have hi1 : Z i i = 1 := by linarith
      have ht : ∀ t : ℝ, 2 * t * Z i j + Z j j ≤ 1 := fun t => by
        have := (hquad t 1).2; rw [hi1] at this; linarith
      have hzij : Z i j = 0 := by
        by_contra hne
        have := ht ((2 - Z j j) / (2 * Z i j))
        have hmul : 2 * ((2 - Z j j) / (2 * Z i j)) * Z i j = 2 - Z j j := by field_simp [hne]
        linarith
      rw [hzij, hi]; norm_num
    · have := (hquad (Z i j) (1 - Z i i)).2
      have hpos : 0 < 1 - Z i i := lt_of_le_of_ne (by linarith) (Ne.symm hi)
      nlinarith

def uMax (s : ℝ) : ℝ :=
  if s ≤ 1 then s ^ 2
  else if s ≤ 2 then 1 + (s - 1) ^ 2
  else 2 + (s - 2) ^ 2

lemma uMax_mono {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) : uMax s₁ ≤ uMax s₂ := by
  unfold uMax
  split_ifs <;> nlinarith

lemma walshZ_exists_eigs {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Z := walshBlock A * (walshBlock A)ᵀ
    ∃ l0 l1 l2 : ℝ,
      0 ≤ l0 ∧ l0 ≤ 1 ∧ 0 ≤ l1 ∧ l1 ≤ 1 ∧ 0 ≤ l2 ∧ l2 ≤ 1 ∧
      Z.trace = l0 + l1 + l2 ∧
      frobNormSq Z = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 ∧
      Z.det = l0 * l1 * l2 := by
  intro Z
  have hHerm : Z.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Z, Matrix.transpose_mul]
  let U : Matrix (Fin 3) (Fin 3) ℝ := hHerm.eigenvectorUnitary
  let lam : Fin 3 → ℝ := hHerm.eigenvalues
  have hspec : Z = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHerm.spectral_theorem
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hlam_bounds : ∀ i : Fin 3, 0 ≤ lam i ∧ lam i ≤ 1 := by
    intro i
    let v : Fin 3 → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hv_eig : Z *ᵥ v = (lam i) • v := hHerm.mulVec_eigenvectorBasis i
    have hv_norm : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hvv : dotProduct v v = 1 := by
      have hsq : ‖hHerm.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
      have hdot : ‖hHerm.eigenvectorBasis i‖ ^ 2 = ∑ k : Fin 3, (v k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => by simp [v, Real.norm_eq_abs, sq_abs]
      simpa [dotProduct, sq] using hdot.symm.trans hsq
    have hq := walshZ_quad_bounds hA v
    have hqv : dotProduct v (Z *ᵥ v) = lam i := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    rw [hqv, hvv] at hq; exact hq
  have htr : Z.trace = lam 0 + lam 1 + lam 2 := by
    rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_three]
  have hfrob : frobNormSq Z = (lam 0) ^ 2 + (lam 1) ^ 2 + (lam 2) ^ 2 := by
    rw [frobNormSq_eq_trace_mul_transpose]
    have hZT : Zᵀ = Z := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm
    rw [hZT]
    have hZ2 : Z * Z = U * Matrix.diagonal (fun i => lam i * lam i) * Uᵀ := by
      calc Z * Z = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by
            rw [hspec]
        _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i * lam i) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
    rw [hZ2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]
    ring
  have hdet : Z.det = lam 0 * lam 1 * lam 2 := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_three]
    have hUdet : U.det * U.det = 1 := by
      have h1 := congr_arg Matrix.det hUU
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact h1
    calc U.det * (lam 0 * lam 1 * lam 2) * U.det
        = (U.det * U.det) * (lam 0 * lam 1 * lam 2) := by ring
      _ = lam 0 * lam 1 * lam 2 := by rw [hUdet, one_mul]
  exact ⟨lam 0, lam 1, lam 2,
    (hlam_bounds 0).1, (hlam_bounds 0).2,
    (hlam_bounds 1).1, (hlam_bounds 1).2,
    (hlam_bounds 2).1, (hlam_bounds 2).2,
    htr, hfrob, hdet⟩

/-- Algebraic cubic determinant upper bound `det(Z) ≤ (s - d0)^2 (s + 2 d0) / 27`. -/
private lemma eig3_det3_bound {l0 l1 l2 d0 : ℝ}
    (h00 : 0 ≤ l0) (h10 : 0 ≤ l1) (h20 : 0 ≤ l2)
    (hd0 : 0 ≤ d0)
    (hd0_le : 2 * d0 ^ 2 ≤ 3 * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) - (l0 + l1 + l2) ^ 2) :
    let s := l0 + l1 + l2
    l0 * l1 * l2 ≤ if s ≤ d0 then 0 else (s - d0) ^ 2 * (s + 2 * d0) / 27 := by
  intro s
  set u := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
  have hu_le_s2 : u ≤ s ^ 2 := by
    have : s ^ 2 - u = 2 * (l0 * l1 + l0 * l2 + l1 * l2) := by dsimp only [s, u]; ring
    have : 0 ≤ l0 * l1 + l0 * l2 + l1 * l2 := by positivity
    linarith
  have hd0_le_s : d0 ≤ s := by nlinarith
  split_ifs with hsd
  · have hs_eq : s = d0 := le_antisymm hsd hd0_le_s
    have hprod0 : l0 * l1 + l0 * l2 + l1 * l2 = 0 := by
      have h1 : 2 * s ^ 2 ≤ 3 * u - s ^ 2 := by simpa only [← hs_eq] using hd0_le
      have h2 : s ^ 2 - u = 2 * (l0 * l1 + l0 * l2 + l1 * l2) := by dsimp only [s, u]; ring
      have h3 : 0 ≤ l0 * l1 + l0 * l2 + l1 * l2 := by positivity
      linarith
    have h01 : l0 * l1 = 0 := by
      have h1 : 0 ≤ l0 * l1 := mul_nonneg h00 h10
      have h2 : 0 ≤ l0 * l2 := mul_nonneg h00 h20
      have h3 : 0 ≤ l1 * l2 := mul_nonneg h10 h20
      linarith
    have : l0 * l1 * l2 = 0 := by rw [h01, zero_mul]
    linarith
  · set dE := Real.sqrt ((3 * u - s ^ 2) / 2)
    have h3u_nn : 0 ≤ (3 * u - s ^ 2) / 2 := by nlinarith
    have hdE_sq : dE ^ 2 = (3 * u - s ^ 2) / 2 := Real.sq_sqrt h3u_nn
    have hdE_nn : 0 ≤ dE := Real.sqrt_nonneg _
    have hd0_le_dE : d0 ≤ dE := by nlinarith
    have hdE_le_s : dE ≤ s := by nlinarith
    have hmono : (s - dE) ^ 2 * (s + 2 * dE) / 27 ≤ (s - d0) ^ 2 * (s + 2 * d0) / 27 := by
      have hdiff : (s - d0) ^ 2 * (s + 2 * d0) - (s - dE) ^ 2 * (s + 2 * dE) =
          (dE - d0) * (dE * (3 * s - 2 * dE - d0) + d0 * (3 * s - 2 * d0 - dE)) := by ring
      have h1 : 0 ≤ dE - d0 := by linarith
      have h2 : 0 ≤ 3 * s - 2 * dE - d0 := by linarith
      have h3 : 0 ≤ 3 * s - 2 * d0 - dE := by linarith
      have hnn : 0 ≤ (dE - d0) * (dE * (3 * s - 2 * dE - d0) + d0 * (3 * s - 2 * d0 - dE)) := by
        positivity
      linarith
    set x0 := l0 - s / 3; set x1 := l1 - s / 3; set x2 := l2 - s / 3
    set r := 2 * dE / 3
    have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
    have hsumx : x0 + x1 + x2 = 0 := by dsimp only [x0, x1, x2, s]; ring
    have hsqx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 3 / 2 * r ^ 2 := by
      have h1 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = (3 * u - s ^ 2) / 3 := by
        dsimp only [x0, x1, x2, s, u]; ring
      rw [h1]; dsimp only [r]; linarith [hdE_sq]
    have hx2_le_r : x2 ≤ r := by
      have h1 : (x0 - x1) ^ 2 = 3 * (r ^ 2 - x2 ^ 2) := by
        have h01 : x0 + x1 = -x2 := by linarith
        calc (x0 - x1) ^ 2 = 2 * (x0 ^ 2 + x1 ^ 2) - (x0 + x1) ^ 2 := by ring
          _ = 2 * (3 / 2 * r ^ 2 - x2 ^ 2) - (-x2) ^ 2 := by rw [h01]; linarith [hsqx]
          _ = 3 * (r ^ 2 - x2 ^ 2) := by ring
      have h2 : x2 ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (x0 - x1)]
      nlinarith
    have hprodx : x0 * x1 * x2 ≤ r ^ 3 / 4 := by
      have h01 : x0 + x1 = -x2 := by linarith
      have h01m : x0 * x1 = x2 ^ 2 - 3 / 4 * r ^ 2 := by
        have h1 : x0 ^ 2 + x1 ^ 2 = 3 / 2 * r ^ 2 - x2 ^ 2 := by linarith
        have h2 : 2 * (x0 * x1) = (x0 + x1) ^ 2 - (x0 ^ 2 + x1 ^ 2) := by ring
        rw [h01, h1] at h2; linarith
      have h1 : x0 * x1 * x2 = x2 ^ 3 - 3 / 4 * r ^ 2 * x2 := by rw [h01m]; ring
      have h2 : r ^ 3 / 4 - (x2 ^ 3 - 3 / 4 * r ^ 2 * x2) = (r - x2) * (2 * x2 + r) ^ 2 / 4 := by
        ring
      have h3 : 0 ≤ (r - x2) * (2 * x2 + r) ^ 2 / 4 := by
        have : 0 ≤ r - x2 := by linarith
        positivity
      linarith
    have hdt_eq : l0 * l1 * l2 = (s ^ 3 - 3 * s * dE ^ 2) / 27 + x0 * x1 * x2 := by
      have h1 : l0 * l1 * l2 = (x0 + s / 3) * (x1 + s / 3) * (x2 + s / 3) := by
        dsimp only [x0, x1, x2]; ring
      have h2 : x0 * x1 + x0 * x2 + x1 * x2 = -dE ^ 2 / 3 := by
        have ha : 2 * (x0 * x1 + x0 * x2 + x1 * x2) = (x0 + x1 + x2) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
          ring
        have hb : 3 / 2 * r ^ 2 = 2 / 3 * dE ^ 2 := by dsimp only [r]; ring
        rw [hsumx, hsqx, hb] at ha; linarith
      have h3 : (x0 + s / 3) * (x1 + s / 3) * (x2 + s / 3) =
          s ^ 3 / 27 + (s / 3) ^ 2 * (x0 + x1 + x2) + (s / 3) * (x0 * x1 + x0 * x2 + x1 * x2) +
          x0 * x1 * x2 := by ring
      rw [h1, h3, hsumx, h2]; ring
    have hr3 : r ^ 3 / 4 = 2 * dE ^ 3 / 27 := by dsimp only [r]; ring
    have hfac : (s ^ 3 - 3 * s * dE ^ 2 + 2 * dE ^ 3) / 27 = (s - dE) ^ 2 * (s + 2 * dE) / 27 := by
      ring
    linarith

lemma eig3_bounds {l0 l1 l2 : ℝ}
    (h00 : 0 ≤ l0) (h01 : l0 ≤ 1) (h10 : 0 ≤ l1) (h11 : l1 ≤ 1)
    (h20 : 0 ≤ l2) (h21 : l2 ≤ 1) :
    let s := l0 + l1 + l2
    let u := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
    let dt := l0 * l1 * l2
    s ^ 2 / 3 ≤ u ∧ u ≤ uMax s ∧ 0 ≤ dt ∧ dt ≤ 1 - s + (s ^ 2 - u) / 2 ∧
    (∀ d0 : ℝ, 0 ≤ d0 → 2 * d0 ^ 2 ≤ 3 * u - s ^ 2 →
      dt ≤ if s ≤ d0 then 0 else (s - d0) ^ 2 * (s + 2 * d0) / 27) := by
  intro s u dt
  have a : 0 ≤ 1 - l0 := by linarith
  have b : 0 ≤ 1 - l1 := by linarith
  have c : 0 ≤ 1 - l2 := by linarith
  refine ⟨by dsimp only [s, u]; nlinarith [sq_nonneg (l0 - l1), sq_nonneg (l0 - l2), sq_nonneg (l1 - l2)],
    ?_, by dsimp only [dt]; positivity, ?_, fun d0 hd0 hle => eig3_det3_bound h00 h10 h20 hd0 hle⟩
  · unfold uMax
    split_ifs with hs1 hs2
    · have : s ^ 2 - u = 2 * (l0 * l1 + l0 * l2 + l1 * l2) := by dsimp only [s, u]; ring
      have : 0 ≤ l0 * l1 + l0 * l2 + l1 * l2 := by positivity
      linarith
    · have hid : 1 + (s - 1) ^ 2 - u = 2 * ((1 - l0) * (1 - l1) * (1 - l2) + l0 * l1 * l2) := by
        dsimp only [s, u]; ring
      have hnn : 0 ≤ (1 - l0) * (1 - l1) * (1 - l2) + l0 * l1 * l2 := by positivity
      linarith
    · have hid : 2 + (s - 2) ^ 2 - u =
          2 * ((1 - l0) * (1 - l1) + (1 - l0) * (1 - l2) + (1 - l1) * (1 - l2)) := by
        dsimp only [s, u]; ring
      have hnn : 0 ≤ (1 - l0) * (1 - l1) + (1 - l0) * (1 - l2) + (1 - l1) * (1 - l2) := by
        positivity
      linarith
  · have hid : 1 - s + (s ^ 2 - u) / 2 - dt = (1 - l0) * (1 - l1) * (1 - l2) := by
      dsimp only [s, u, dt]; ring
    have hnn : 0 ≤ (1 - l0) * (1 - l1) * (1 - l2) := by positivity
    linarith

lemma walshZ_det_le_abc {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Z := walshBlock A * (walshBlock A)ᵀ
    Z.det ≤ Z 0 0 * Z 1 1 * Z 2 2 := by
  intro Z
  set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
  set d := Z 0 1; set e := Z 0 2; set f := Z 1 2
  have hsym10 : Z 1 0 = d := by simp [Z, d, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsym20 : Z 2 0 = e := by simp [Z, e, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsym21 : Z 2 1 = f := by simp [Z, f, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hdet : Z.det = a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 := by
    rw [Matrix.det_fin_three, hsym10, hsym20, hsym21]; dsimp only [a, b, c, d, e, f]; ring
  have ha0 : 0 ≤ a := by
    simp only [a, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, ← sq]
    positivity
  have hc0 : 0 ≤ c := by
    simp only [c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, ← sq]
    positivity
  have he2 : e ^ 2 ≤ a * c := (walshZ_minor_bounds hA 0 2 (by decide)).1
  have hf2 : f ^ 2 ≤ b * c := (walshZ_minor_bounds hA 1 2 (by decide)).1
  by_cases hc : c = 0
  · have he0 : e = 0 := by
      have : e ^ 2 ≤ 0 := by rw [hc, mul_zero] at he2; exact he2
      nlinarith [sq_nonneg e]
    have hf0 : f = 0 := by
      have : f ^ 2 ≤ 0 := by rw [hc, mul_zero] at hf2; exact hf2
      nlinarith [sq_nonneg f]
    rw [hdet, hc, he0, hf0]; ring_nf; linarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have hmul : c * (a * b * c - Z.det) =
        (c * d - e * f) ^ 2 + e ^ 2 * (b * c - f ^ 2) + a * c * f ^ 2 := by
      rw [hdet]; ring
    have hnn : 0 ≤ c * (a * b * c - Z.det) := by
      rw [hmul]
      have h1 : 0 ≤ (c * d - e * f) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ e ^ 2 * (b * c - f ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      have h3 : 0 ≤ a * c * f ^ 2 := by positivity
      linarith
    have : 0 ≤ a * b * c - Z.det := nonneg_of_mul_nonneg_right hnn hcpos
    linarith

/-! ## Section 5: Zero-Sqrt 2-Secant Quartic Bound `q2(R)` (Lemma L3) -/

def qStar (R : ℝ) : ℝ :=
  if R ≤ 1 / 3 then R ^ 2 / 3
  else if R ≤ 1 / 2 then
    let t := Real.sqrt (6 * R - 2)
    (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432
  else (1 - R) ^ 2 / 4

def q2 (R : ℝ) : ℝ :=
  if R ≤ 1 / 3 then R ^ 2 / 3
  else if R ≤ 3 / 8 then (57 * R + 13) / 864
  else if R ≤ 1 / 2 then (314 * R - 49) / 1728
  else (1 - R) ^ 2 / 4

lemma qStar_le_q2 {R : ℝ} (_h0 : 0 ≤ R) (_h1 : R ≤ 1) : qStar R ≤ q2 R := by
  unfold qStar q2
  by_cases h13 : R ≤ 1 / 3
  · rw [if_pos h13, if_pos h13]
  · rw [if_neg h13, if_neg h13]
    by_cases h38 : R ≤ 3 / 8
    · have h12 : R ≤ 1 / 2 := by linarith
      rw [if_pos h12, if_pos h38]
      set t := Real.sqrt (6 * R - 2)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = 6 * R - 2 := Real.sq_sqrt (by linarith)
      have hR : R = (t ^ 2 + 2) / 6 := by linarith
      have ht_le : t ≤ 1 / 2 := by nlinarith
      have hid : (57 * R + 13) / 864 - (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 =
          t ^ 2 * (1 - 2 * t) * (19 + 6 * t) / 1728 := by rw [hR]; ring
      have hnn : 0 ≤ t ^ 2 * (1 - 2 * t) * (19 + 6 * t) / 1728 := by
        have : 0 ≤ 1 - 2 * t := by linarith
        positivity
      linarith
    · rw [if_neg h38]
      by_cases h12 : R ≤ 1 / 2
      · rw [if_pos h12, if_pos h12]
        set t := Real.sqrt (6 * R - 2)
        have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
        have ht2 : t ^ 2 = 6 * R - 2 := Real.sq_sqrt (by linarith)
        have hR : R = (t ^ 2 + 2) / 6 := by linarith
        have ht_ge : 1 / 2 ≤ t := by nlinarith
        have ht_le : t ≤ 1 := by nlinarith
        have hid : (314 * R - 49) / 1728 - (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 =
            (1 - t) * (2 * t - 1) * (18 * t ^ 2 + 75 * t + 25) / 5184 := by rw [hR]; ring
        have hnn : 0 ≤ (1 - t) * (2 * t - 1) * (18 * t ^ 2 + 75 * t + 25) / 5184 := by
          have ha : 0 ≤ 1 - t := by linarith
          have hb : 0 ≤ 2 * t - 1 := by linarith
          positivity
        linarith
      · rw [if_neg h12, if_neg h12]

private lemma quartic_3vec_sorted_le_qStar {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hs1 : a + b + c ≤ 1) :
    a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 ≤ qStar (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  set p1 := a + b + c
  set R := a ^ 2 + b ^ 2 + c ^ 2
  set p2 := a * b + a * c + b * c
  set p3 := a * b * c
  have hp1_nn : 0 ≤ p1 := by linarith
  have hp2_eq : p2 = (p1 ^ 2 - R) / 2 := by dsimp only [p1, R, p2]; ring
  have hp2_nn : 0 ≤ p2 := by dsimp only [p2]; positivity
  have hp3_nn : 0 ≤ p3 := by dsimp only [p3]; positivity
  have hq_eq : a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 = p2 ^ 2 - 2 * p1 * p3 := by
    dsimp only [p1, p2, p3]; ring
  have hR_le_p1sq : R ≤ p1 ^ 2 := by
    have : p1 ^ 2 - R = 2 * p2 := by linarith [hp2_eq]
    linarith
  have hp1sq_le_3R : p1 ^ 2 ≤ 3 * R := by
    have : 3 * R - p1 ^ 2 = (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by dsimp only [p1, R]; ring
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  unfold qStar
  by_cases h13 : R ≤ 1 / 3
  · rw [if_pos h13]
    have : R ^ 2 - 3 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) =
        ((a ^ 2 - b ^ 2) ^ 2 + (a ^ 2 - c ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2) / 2 := by
      dsimp only [R]; ring
    linarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - c ^ 2)]
  · rw [if_neg h13]
    by_cases h12 : R ≤ 1 / 2
    · rw [if_pos h12]
      set t := Real.sqrt (6 * R - 2)
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = 6 * R - 2 := Real.sq_sqrt (by linarith)
      have hR_t : R = (t ^ 2 + 2) / 6 := by linarith
      have ht_le1 : t ≤ 1 := by nlinarith only [ht_nn, ht2, h12]
      by_cases hp12R : p1 ^ 2 ≤ 2 * R
      · have hp2_le : p2 ≤ R / 2 := by linarith only [hp2_eq, hp12R]
        have hq_R4 : a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 ≤ R ^ 2 / 4 := by
          have : p2 ^ 2 ≤ (R / 2) ^ 2 := by nlinarith only [hp2_nn, hp2_le]
          have : 0 ≤ 2 * p1 * p3 := by positivity
          linarith only [hq_eq, this, ‹p2 ^ 2 ≤ (R / 2) ^ 2›]
        have hid : (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 - R ^ 2 / 4 =
            (1 - t) ^ 2 * (1 + 2 * t) / 108 := by rw [hR_t]; ring
        have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) / 108 := by positivity
        linarith only [hq_R4, hid, hnn]
      · push Not at hp12R
        have hp1_pos : 0 < p1 := by
          have hR_pos : 0 < R := by linarith only [h13]
          nlinarith only [hp1_nn, hR_pos, hp12R]
        set u := Real.sqrt (6 * R / p1 ^ 2 - 2)
        have hu_arg_nn : 0 ≤ 6 * R / p1 ^ 2 - 2 := by
          rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hp1_pos)]; linarith only [hp1sq_le_3R]
        have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
        have hu2 : u ^ 2 = 6 * R / p1 ^ 2 - 2 := Real.sq_sqrt hu_arg_nn
        have hR_u : 6 * R = p1 ^ 2 * (u ^ 2 + 2) := by
          have hp1sq_ne : p1 ^ 2 ≠ 0 := (sq_pos_of_pos hp1_pos).ne'
          have h1 := congr_arg (fun z => z * p1 ^ 2) hu2
          field_simp [hp1sq_ne] at h1; linarith
        have hu_le1 : u ≤ 1 := by
          have hdiff : p1 ^ 2 * (u ^ 2 - 1) = p1 ^ 2 * (u ^ 2 + 2) - 3 * p1 ^ 2 := by ring
          have h1 : p1 ^ 2 * (u ^ 2 - 1) ≤ 0 := by linarith only [hdiff, hp12R, hR_u]
          have h2 : u ^ 2 - 1 ≤ 0 := nonpos_of_mul_nonpos_right h1 (sq_pos_of_pos hp1_pos)
          nlinarith only [hu_nn, h2]
        have ht_le_u : t ≤ u := by
          have hp1_le : p1 ≤ 1 := hs1
          have hp1_le1 : p1 ^ 2 ≤ 1 := by nlinarith only [hp1_nn, hp1_le]
          have hR_nn : 0 ≤ 6 * R := by linarith only [h13]
          have h1 : 6 * R ≤ 6 * R / p1 ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hp1_pos)]; nlinarith only [hR_nn, hp1_le1]
          have htu2 : t ^ 2 ≤ u ^ 2 := by linarith only [ht2, hu2, h1]
          nlinarith only [ht_nn, hu_nn, htu2]
        set w := p1 * (2 + u) / 6
        set w' := p1 * (2 - u) / 6
        have hp2_u : p2 = p1 ^ 2 * (4 - u ^ 2) / 12 := by rw [hp2_eq]; linarith only [hR_u]
        have hquad_g' : ∀ z : ℝ, 3 * z ^ 2 - 2 * p1 * z + p2 = 3 * (z - w') * (z - w) := fun z => by
          rw [hp2_u]; dsimp only [w, w']; ring
        have hg'b : (b - w') * (b - w) ≤ 0 := by
          have h1 : 3 * b ^ 2 - 2 * p1 * b + p2 = (b - a) * (b - c) := by dsimp only [p1, p2]; ring
          have h2 : (b - a) * (b - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith only [h1, h2, hquad_g' b]
        have hg'c : 0 ≤ (c - w') * (c - w) := by
          have h1 : 3 * c ^ 2 - 2 * p1 * c + p2 = (c - a) * (c - b) := by dsimp only [p1, p2]; ring
          have h2 : 0 ≤ (c - a) * (c - b) := mul_nonneg (by linarith) (by linarith)
          linarith only [h1, h2, hquad_g' c]
        have hw'_le_w : w' ≤ w := by
          have : w - w' = p1 * u / 3 := by dsimp only [w, w']; ring
          have : 0 ≤ p1 * u / 3 := by positivity
          linarith only [this, ‹w - w' = p1 * u / 3›]
        have hb_le_w : b ≤ w := by
          by_contra hgt; push Not at hgt
          have h1 : 0 < b - w := by linarith only [hgt]
          have h2 : 0 < b - w' := by linarith only [hgt, hw'_le_w]
          linarith only [hg'b, mul_pos h2 h1]
        have hw_le_c : w ≤ c := by
          by_contra hgt; push Not at hgt
          have h1 : c - w < 0 := by linarith only [hgt]
          have hw'_le_b : w' ≤ b := by
            by_contra hlt; push Not at hlt
            have ha1 : b - w' < 0 := by linarith only [hlt]
            have ha2 : b - w < 0 := by linarith only [hlt, hw'_le_w]
            linarith only [hg'b, mul_pos_of_neg_of_neg ha1 ha2]
          by_cases hcw' : c = w'
          · have hp1_le3c : p1 ≤ 3 * c := by dsimp only [p1]; linarith only [hab, hbc]
            have hw_diff : w - w' = 2 / 3 * (p1 - 3 * w') := by dsimp only [w, w']; ring
            linarith only [hp1_le3c, hcw', hw_diff, hgt]
          · have h2 : 0 < c - w' := lt_of_le_of_ne (by linarith only [hbc, hw'_le_b])
              (by intro h; exact hcw' (by linarith only [h]))
            linarith only [hg'c, mul_neg_of_pos_of_neg h2 h1]
        have hp3_ge : w ^ 3 - p1 * w ^ 2 + p2 * w ≤ p3 := by
          have hid : (w - a) * (w - b) * (w - c) = w ^ 3 - p1 * w ^ 2 + p2 * w - p3 := by
            dsimp only [p1, p2, p3]; ring
          have h1 : 0 ≤ (w - a) * (w - b) := mul_nonneg (by linarith only [hab, hb_le_w]) (by linarith only [hb_le_w])
          have hle0 : (w - a) * (w - b) * (w - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith only [hw_le_c])
          linarith only [hid, hle0]
        have hq_hu : a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 ≤
            p1 ^ 4 * (16 + 8 * u ^ 3 + 3 * u ^ 4) / 432 := by
          have hid : p2 ^ 2 - 2 * p1 * (w ^ 3 - p1 * w ^ 2 + p2 * w) =
              p1 ^ 4 * (16 + 8 * u ^ 3 + 3 * u ^ 4) / 432 := by rw [hp2_u]; dsimp only [w]; ring
          have hmul : 2 * p1 * (w ^ 3 - p1 * w ^ 2 + p2 * w) ≤ 2 * p1 * p3 :=
            mul_le_mul_of_nonneg_left hp3_ge (by linarith only [hp1_nn])
          linarith only [hq_eq, hid, hmul]
        have hht_ge_hu : (16 + 8 * u ^ 3 + 3 * u ^ 4) / (u ^ 2 + 2) ^ 2 ≤
            (16 + 8 * t ^ 3 + 3 * t ^ 4) / (t ^ 2 + 2) ^ 2 := by
          have hid_v : ∀ v : ℝ, 16 + 8 * v ^ 3 + 3 * v ^ 4 =
              3 * (v ^ 2 + 2) ^ 2 + 4 * ((1 - v) ^ 2 * (1 + 2 * v)) := fun v => by ring
          rw [hid_v u, hid_v t]
          have hdu_pos : 0 < (u ^ 2 + 2) ^ 2 := by positivity
          have hdt_pos : 0 < (t ^ 2 + 2) ^ 2 := by positivity
          rw [add_div, add_div, mul_div_cancel_right₀ _ hdu_pos.ne',
            mul_div_cancel_right₀ _ hdt_pos.ne']
          have hnum_le : (1 - u) ^ 2 * (1 + 2 * u) ≤ (1 - t) ^ 2 * (1 + 2 * t) := by
            have hnum : (1 - t) ^ 2 * (1 + 2 * t) - (1 - u) ^ 2 * (1 + 2 * u) =
                (u - t) * (u * (3 - 2 * u - t) + t * (3 - 2 * t - u)) := by ring
            have h1 : 0 ≤ u - t := by linarith only [ht_le_u]
            have h2 : 0 ≤ 3 - 2 * u - t := by linarith only [hu_le1, ht_le1]
            have h3 : 0 ≤ 3 - 2 * t - u := by linarith only [hu_le1, ht_le1]
            have hnn : 0 ≤ (u - t) * (u * (3 - 2 * u - t) + t * (3 - 2 * t - u)) := by positivity
            linarith only [hnum, hnn]
          have hden_le : (t ^ 2 + 2) ^ 2 ≤ (u ^ 2 + 2) ^ 2 := by
            have htu2 : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ht_nn ht_le_u 2
            exact pow_le_pow_left₀ (by positivity) (by linarith only [htu2]) 2
          have hdiv : 4 * ((1 - u) ^ 2 * (1 + 2 * u)) / (u ^ 2 + 2) ^ 2 ≤
              4 * ((1 - t) ^ 2 * (1 + 2 * t)) / (t ^ 2 + 2) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith only [hnum_le]) hdt_pos hden_le
          linarith only [hdiv]
        have hconv : p1 ^ 4 * (16 + 8 * u ^ 3 + 3 * u ^ 4) / 432 =
            (R ^ 2 / 12) * ((16 + 8 * u ^ 3 + 3 * u ^ 4) / (u ^ 2 + 2) ^ 2) := by
          have hdu_ne : (u ^ 2 + 2) ^ 2 ≠ 0 := by positivity
          have h1 : 36 * R ^ 2 = p1 ^ 4 * (u ^ 2 + 2) ^ 2 := by
            have := congr_arg (fun z => z ^ 2) hR_u; linarith
          field_simp [hdu_ne]; linarith only [h1]
        have hconv_t : (16 + 8 * t ^ 3 + 3 * t ^ 4) / 432 =
            (R ^ 2 / 12) * ((16 + 8 * t ^ 3 + 3 * t ^ 4) / (t ^ 2 + 2) ^ 2) := by
          have hdt_ne : (t ^ 2 + 2) ^ 2 ≠ 0 := by positivity
          have h1 : 36 * R ^ 2 = (t ^ 2 + 2) ^ 2 := by rw [hR_t]; ring
          field_simp [hdt_ne]; linarith only [h1]
        rw [hconv_t]
        calc a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2
            ≤ p1 ^ 4 * (16 + 8 * u ^ 3 + 3 * u ^ 4) / 432 := hq_hu
          _ = (R ^ 2 / 12) * ((16 + 8 * u ^ 3 + 3 * u ^ 4) / (u ^ 2 + 2) ^ 2) := hconv
          _ ≤ (R ^ 2 / 12) * ((16 + 8 * t ^ 3 + 3 * t ^ 4) / (t ^ 2 + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hht_ge_hu (by positivity)
    · rw [if_neg h12, hq_eq, hp2_eq]
      have hp1_le : p1 ≤ 1 := hs1
      have h1 : 0 ≤ p1 ^ 2 - R := by linarith only [hR_le_p1sq]
      have h2 : p1 ^ 2 - R ≤ 1 - R := by nlinarith only [hp1_nn, hp1_le]
      have h3 : ((p1 ^ 2 - R) / 2) ^ 2 ≤ (1 - R) ^ 2 / 4 := by nlinarith only [h1, h2]
      have h4 : 0 ≤ 2 * p1 * p3 := by positivity
      linarith only [h3, h4]

lemma quartic_3vec_le_qStar {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z ≤ 1) :
    x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 ≤ qStar (x ^ 2 + y ^ 2 + z ^ 2) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact quartic_3vec_sorted_le_qStar hx hxy hyz hsum
    · rcases le_total x z with hxz | hzx
      · have h := quartic_3vec_sorted_le_qStar hx hxz hzy (by linarith)
        rw [show x ^ 2 + z ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring] at h; linarith
      · have h := quartic_3vec_sorted_le_qStar hz hzx hxy (by linarith)
        rw [show z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring] at h; linarith
  · rcases le_total x z with hxz | hzx
    · have h := quartic_3vec_sorted_le_qStar hy hyx hxz (by linarith)
      rw [show y ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring] at h; linarith
    · rcases le_total y z with hyz | hzy
      · have h := quartic_3vec_sorted_le_qStar hy hyz hzx (by linarith)
        rw [show y ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring] at h; linarith
      · have h := quartic_3vec_sorted_le_qStar hz hzy hyx (by linarith)
        rw [show z ^ 2 + y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring] at h; linarith

lemma quartic_3vec_le_q2 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z ≤ 1) :
    x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 ≤ q2 (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hR0 : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have hR1 : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by nlinarith
  exact (quartic_3vec_le_qStar hx hy hz hsum).trans (qStar_le_q2 hR0 hR1)

/-! ### Monotonicity, Piecewise Convexity of `q2`, and Monotone `psi0`, `psi1`, `psi3` -/

lemma q2_mono_left {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) : q2 x ≤ q2 y := by
  unfold q2; split_ifs <;> nlinarith

lemma q2_anti_right {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : q2 y ≤ q2 x := by
  unfold q2; split_ifs <;> nlinarith

lemma q2_le_inv16 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : q2 x ≤ 1 / 16 := by
  unfold q2; split_ifs <;> nlinarith

lemma q2_at_third : q2 (1 / 3) = 1 / 27 := by unfold q2; norm_num
lemma q2_at_half : q2 (1 / 2) = 1 / 16 := by unfold q2; norm_num

lemma q2_convex_piece {lo hi x y t : ℝ}
    (hpiece : (0 ≤ lo ∧ hi ≤ 1 / 3) ∨ (1 / 3 ≤ lo ∧ hi ≤ 1 / 2) ∨ (1 / 2 ≤ lo ∧ hi ≤ 1))
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hy1 : lo ≤ y) (hy2 : y ≤ hi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    q2 ((1 - t) * x + t * y) ≤ (1 - t) * q2 x + t * q2 y := by
  have hconv_in : lo ≤ (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ hi := by
    constructor <;> nlinarith
  rcases hpiece with ⟨h0, h13⟩ | ⟨h13, h12⟩ | ⟨h12, h1⟩
  · have hq : ∀ z : ℝ, lo ≤ z → z ≤ hi → q2 z = z ^ 2 / 3 := fun z _ hz2 => by
      unfold q2; rw [if_pos (by linarith)]
    rw [hq _ hconv_in.1 hconv_in.2, hq x hx1 hx2, hq y hy1 hy2]
    have hid : (1 - t) * (x ^ 2 / 3) + t * (y ^ 2 / 3) - ((1 - t) * x + t * y) ^ 2 / 3 =
        t * (1 - t) * (x - y) ^ 2 / 3 := by ring
    have hnn : 0 ≤ t * (1 - t) * (x - y) ^ 2 / 3 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith
  · have hq_max : ∀ z : ℝ, 1 / 3 ≤ z → z ≤ 1 / 2 →
        q2 z = max ((57 * z + 13) / 864) ((314 * z - 49) / 1728) := by
      intro z hz1 hz2
      unfold q2
      by_cases h13le : z ≤ 1 / 3
      · have h13eq : z = 1 / 3 := le_antisymm h13le hz1
        subst h13eq; norm_num
      · rw [if_neg h13le]
        by_cases h38 : z ≤ 3 / 8
        · rw [if_pos h38]; symm; exact max_eq_left (by linarith)
        · rw [if_neg h38, if_pos hz2]; symm; exact max_eq_right (by linarith)
    rw [hq_max _ (by linarith) (by linarith), hq_max x (by linarith) (by linarith),
      hq_max y (by linarith) (by linarith)]
    apply max_le
    · have hlx := le_max_left ((57 * x + 13) / 864) ((314 * x - 49) / 1728)
      have hly := le_max_left ((57 * y + 13) / 864) ((314 * y - 49) / 1728)
      nlinarith
    · have hrx := le_max_right ((57 * x + 13) / 864) ((314 * x - 49) / 1728)
      have hry := le_max_right ((57 * y + 13) / 864) ((314 * y - 49) / 1728)
      nlinarith
  · have hq : ∀ z : ℝ, 1 / 2 ≤ z → z ≤ 1 → q2 z = (1 - z) ^ 2 / 4 := fun z hz1 _ => by
      unfold q2
      by_cases h12le : z ≤ 1 / 2
      · have h12eq : z = 1 / 2 := le_antisymm h12le hz1
        subst h12eq; norm_num
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg h12le]
    rw [hq _ (by linarith) (by linarith), hq x (by linarith) (by linarith),
      hq y (by linarith) (by linarith)]
    have hid : (1 - t) * ((1 - x) ^ 2 / 4) + t * ((1 - y) ^ 2 / 4) -
        (1 - ((1 - t) * x + t * y)) ^ 2 / 4 = t * (1 - t) * (x - y) ^ 2 / 4 := by ring
    have hnn : 0 ≤ t * (1 - t) * (x - y) ^ 2 / 4 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith

lemma q2_slide_pair {lx hx ly hy x y : ℝ}
    (hpx : (0 ≤ lx ∧ hx ≤ 1 / 3) ∨ (1 / 3 ≤ lx ∧ hx ≤ 1 / 2) ∨ (1 / 2 ≤ lx ∧ hx ≤ 1))
    (hpy : (0 ≤ ly ∧ hy ≤ 1 / 3) ∨ (1 / 3 ≤ ly ∧ hy ≤ 1 / 2) ∨ (1 / 2 ≤ ly ∧ hy ≤ 1))
    (hx1 : lx ≤ x) (hx2 : x ≤ hx) (hy1 : ly ≤ y) (hy2 : y ≤ hy) :
    ∃ x' y' : ℝ, lx ≤ x' ∧ x' ≤ hx ∧ ly ≤ y' ∧ y' ≤ hy ∧ x' + y' = x + y ∧
      q2 x + q2 y ≤ q2 x' + q2 y' ∧ (x' = lx ∨ x' = hx ∨ y' = ly ∨ y' = hy) := by
  let a := max (lx - x) (y - hy)
  let b := min (hx - x) (y - ly)
  have ha0 : a ≤ 0 := max_le (by linarith) (by linarith)
  have hb0 : 0 ≤ b := le_min (by linarith) (by linarith)
  have hin : ∀ δ : ℝ, a ≤ δ → δ ≤ b →
      lx ≤ x + δ ∧ x + δ ≤ hx ∧ ly ≤ y - δ ∧ y - δ ≤ hy := fun δ hda hdb => by
    have h1 : lx - x ≤ δ := (le_max_left _ _).trans hda
    have h2 : y - hy ≤ δ := (le_max_right _ _).trans hda
    have h3 : δ ≤ hx - x := hdb.trans (min_le_left _ _)
    have h4 : δ ≤ y - ly := hdb.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ha_in := hin a le_rfl (ha0.trans hb0)
  have hb_in := hin b (ha0.trans hb0) le_rfl
  by_cases hab : a = b
  · have ha_eq0 : a = 0 := le_antisymm ha0 (hab ▸ hb0)
    have hbd : x = lx ∨ y = hy := by
      rcases max_choice (lx - x) (y - hy) with h | h
      · left; linarith
      · right; linarith
    exact ⟨x, y, hx1, hx2, hy1, hy2, rfl, le_rfl, by rcases hbd with h | h <;> tauto⟩
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (ha0.trans hb0) hab)
    let t := (-a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1t : 1 - t = b / (b - a) := by dsimp only [t]; field_simp [hpos.ne']; ring
    have hx_comb : (1 - t) * (x + a) + t * (x + b) = x := by
      rw [h1t]; dsimp only [t]; field_simp [hpos.ne']; ring
    have hy_comb : (1 - t) * (y - a) + t * (y - b) = y := by
      rw [h1t]; dsimp only [t]; field_simp [hpos.ne']; ring
    have hcx := q2_convex_piece hpx ha_in.1 ha_in.2.1 hb_in.1 hb_in.2.1 ht0 ht1
    have hcy := q2_convex_piece hpy ha_in.2.2.1 ha_in.2.2.2 hb_in.2.2.1 hb_in.2.2.2 ht0 ht1
    rw [hx_comb] at hcx; rw [hy_comb] at hcy
    have hsum_le : q2 x + q2 y ≤
        (1 - t) * (q2 (x + a) + q2 (y - a)) + t * (q2 (x + b) + q2 (y - b)) := by linarith
    rcases le_total (q2 (x + a) + q2 (y - a)) (q2 (x + b) + q2 (y - b)) with hle | hge
    · refine ⟨x + b, y - b, hb_in.1, hb_in.2.1, hb_in.2.2.1, hb_in.2.2.2, by ring, by nlinarith, ?_⟩
      rcases min_choice (hx - x) (y - ly) with h | h
      · right; left; dsimp only [b]; linarith
      · right; right; left; dsimp only [b]; linarith
    · refine ⟨x + a, y - a, ha_in.1, ha_in.2.1, ha_in.2.2.1, ha_in.2.2.2, by ring, by nlinarith, ?_⟩
      rcases max_choice (lx - x) (y - hy) with h | h
      · left; dsimp only [a]; linarith
      · right; right; right; dsimp only [a]; linarith

lemma Phi1_vertex_bound {Cmax x0 x1 x2 : ℝ} (_hCm0 : 0 ≤ Cmax) (hCm1 : Cmax ≤ 1)
    (hx0a : 0 ≤ x0) (hx0b : x0 ≤ Cmax) (hx1a : 0 ≤ x1) (hx1b : x1 ≤ Cmax)
    (hx2a : 0 ≤ x2) (hx2b : x2 ≤ Cmax) :
    ∃ p q : ℝ,
      (p = 0 ∨ (p = 1 / 3 ∧ 1 / 3 ≤ Cmax) ∨ (p = 1 / 2 ∧ 1 / 2 ≤ Cmax) ∨ p = Cmax) ∧
      (q = 0 ∨ (q = 1 / 3 ∧ 1 / 3 ≤ Cmax) ∨ (q = 1 / 2 ∧ 1 / 2 ≤ Cmax) ∨ q = Cmax) ∧
      0 ≤ x0 + x1 + x2 - p - q ∧ x0 + x1 + x2 - p - q ≤ Cmax ∧
      q2 x0 + q2 x1 + q2 x2 ≤ q2 p + q2 q + q2 (x0 + x1 + x2 - p - q) := by
  let isBP (r : ℝ) : Prop :=
    r = 0 ∨ (r = 1 / 3 ∧ 1 / 3 ≤ Cmax) ∨ (r = 1 / 2 ∧ 1 / 2 ≤ Cmax) ∨ r = Cmax
  have hpiece_of : ∀ x : ℝ, 0 ≤ x → x ≤ Cmax →
      ∃ lo hi : ℝ, lo ≤ x ∧ x ≤ hi ∧ 0 ≤ lo ∧ hi ≤ Cmax ∧ isBP lo ∧ isBP hi ∧
        ((0 ≤ lo ∧ hi ≤ 1 / 3) ∨ (1 / 3 ≤ lo ∧ hi ≤ 1 / 2) ∨ (1 / 2 ≤ lo ∧ hi ≤ 1)) := by
    intro x hx0 hxC
    by_cases h1 : x ≤ 1 / 3
    · refine ⟨0, min (1 / 3) Cmax, hx0, le_min h1 hxC, le_rfl, min_le_right _ _,
        Or.inl rfl, ?_, Or.inl ⟨le_rfl, min_le_left _ _⟩⟩
      rcases le_total (1 / 3) Cmax with h | h
      · rw [min_eq_left h]; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · rw [min_eq_right h]; exact Or.inr (Or.inr (Or.inr rfl))
    · push Not at h1
      have h13C : 1 / 3 ≤ Cmax := by linarith
      by_cases h2 : x ≤ 1 / 2
      · refine ⟨1 / 3, min (1 / 2) Cmax, h1.le, le_min h2 hxC, by norm_num, min_le_right _ _,
          Or.inr (Or.inl ⟨rfl, h13C⟩), ?_, Or.inr (Or.inl ⟨le_rfl, min_le_left _ _⟩)⟩
        rcases le_total (1 / 2) Cmax with h | h
        · rw [min_eq_left h]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
        · rw [min_eq_right h]; exact Or.inr (Or.inr (Or.inr rfl))
      · push Not at h2
        have h12C : 1 / 2 ≤ Cmax := by linarith
        exact ⟨1 / 2, Cmax, h2.le, hxC, by norm_num, le_rfl,
          Or.inr (Or.inr (Or.inl ⟨rfl, h12C⟩)), Or.inr (Or.inr (Or.inr rfl)),
          Or.inr (Or.inr ⟨le_rfl, hCm1⟩)⟩
  -- Clean helper: given one coordinate `p` already in `isBP` and two others in convex pieces,
  -- one slide finishes the theorem!
  have hfinish : ∀ {p u v lu hu lv hv : ℝ},
      isBP p → p + u + v = x0 + x1 + x2 → q2 x0 + q2 x1 + q2 x2 ≤ q2 p + q2 u + q2 v →
      lu ≤ u → u ≤ hu → lv ≤ v → v ≤ hv →
      0 ≤ lu → hu ≤ Cmax → 0 ≤ lv → hv ≤ Cmax →
      isBP lu → isBP hu → isBP lv → isBP hv →
      ((0 ≤ lu ∧ hu ≤ 1 / 3) ∨ (1 / 3 ≤ lu ∧ hu ≤ 1 / 2) ∨ (1 / 2 ≤ lu ∧ hu ≤ 1)) →
      ((0 ≤ lv ∧ hv ≤ 1 / 3) ∨ (1 / 3 ≤ lv ∧ hv ≤ 1 / 2) ∨ (1 / 2 ≤ lv ∧ hv ≤ 1)) →
      ∃ p' q' : ℝ, isBP p' ∧ isBP q' ∧
        0 ≤ x0 + x1 + x2 - p' - q' ∧ x0 + x1 + x2 - p' - q' ≤ Cmax ∧
        q2 x0 + q2 x1 + q2 x2 ≤ q2 p' + q2 q' + q2 (x0 + x1 + x2 - p' - q') := by
    intro p u v lu hu lv hv hp hsum hq hu1 hu2 hv1 hv2 hlu0 hhuC hlv0 hhvC
      hbplu hbphu hbplv hbphv hpu hpv
    obtain ⟨u', v', hu'1, hu'2, hv'1, hv'2, hsuv, hquv, hhit⟩ :=
      q2_slide_pair hpu hpv hu1 hu2 hv1 hv2
    rcases hhit with heq | heq | heq | heq
    · refine ⟨p, u', hp, heq ▸ hbplu, by linarith, by linarith, ?_⟩
      have hz : x0 + x1 + x2 - p - u' = v' := by linarith
      rw [hz]; linarith
    · refine ⟨p, u', hp, heq ▸ hbphu, by linarith, by linarith, ?_⟩
      have hz : x0 + x1 + x2 - p - u' = v' := by linarith
      rw [hz]; linarith
    · refine ⟨p, v', hp, heq ▸ hbplv, by linarith, by linarith, ?_⟩
      have hz : x0 + x1 + x2 - p - v' = u' := by linarith
      rw [hz]; linarith
    · refine ⟨p, v', hp, heq ▸ hbphv, by linarith, by linarith, ?_⟩
      have hz : x0 + x1 + x2 - p - v' = u' := by linarith
      rw [hz]; linarith
  obtain ⟨l0, h0, h0a, h0b, h0l0, h0hC, hbp0l, hbp0h, hp0⟩ := hpiece_of x0 hx0a hx0b
  obtain ⟨l1, h1, h1a, h1b, h1l0, h1hC, hbp1l, hbp1h, hp1⟩ := hpiece_of x1 hx1a hx1b
  obtain ⟨l2, h2, h2a, h2b, h2l0, h2hC, hbp2l, hbp2h, hp2⟩ := hpiece_of x2 hx2a hx2b
  obtain ⟨y0, y1, hy0a, hy0b, hy1a, hy1b, hsum01, hq01, hhit1⟩ :=
    q2_slide_pair hp0 hp1 h0a h0b h1a h1b
  rcases hhit1 with heq | heq | heq | heq
  · exact hfinish (heq ▸ hbp0l) (by linarith) (by linarith) hy1a hy1b h2a h2b
      h1l0 h1hC h2l0 h2hC hbp1l hbp1h hbp2l hbp2h hp1 hp2
  · exact hfinish (heq ▸ hbp0h) (by linarith) (by linarith) hy1a hy1b h2a h2b
      h1l0 h1hC h2l0 h2hC hbp1l hbp1h hbp2l hbp2h hp1 hp2
  · exact hfinish (heq ▸ hbp1l) (by linarith) (by linarith) hy0a hy0b h2a h2b
      h0l0 h0hC h2l0 h2hC hbp0l hbp0h hbp2l hbp2h hp0 hp2
  · exact hfinish (heq ▸ hbp1h) (by linarith) (by linarith) hy0a hy0b h2a h2b
      h0l0 h0hC h2l0 h2hC hbp0l hbp0h hbp2l hbp2h hp0 hp2

def psi0 (R : ℝ) : ℝ := (5 / 32) * R ^ 2 - (3 / 8) * q2 R
def psi1 (R : ℝ) : ℝ := -(1 / 16) * R ^ 2 - (3 / 8) * q2 R
def psi3 (R : ℝ) : ℝ := (1 / 16) * R ^ 2 - (3 / 8) * q2 R

lemma psi0_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : psi0 x ≤ psi0 y := by
  unfold psi0 q2; split_ifs <;> nlinarith

lemma psi1_iv_ge {lo hi x : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    min (min (psi1 lo) (psi1 hi)) (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -5 / 128 else psi1 lo) ≤
      psi1 x := by
  have hle_lo_hi : ∀ a b : ℝ, 0 ≤ a → a ≤ x → x ≤ b → b ≤ 1 →
      ((b ≤ 1 / 2) ∨ (1 / 2 ≤ a)) → min (psi1 a) (psi1 b) ≤ psi1 x := by
    intro a b ha hax hxb hb hcase
    rcases hcase with hb2 | ha2
    · have : psi1 b ≤ psi1 x := by unfold psi1 q2; split_ifs <;> nlinarith
      exact (min_le_right _ _).trans this
    · have hq : ∀ z : ℝ, 1 / 2 ≤ z → z ≤ 1 → psi1 z = (-3 + 6 * z - 5 * z ^ 2) / 32 := by
        intro z hz1 _
        unfold psi1 q2
        by_cases h : z ≤ 1 / 2
        · have heq : z = 1 / 2 := le_antisymm h hz1
          subst heq; norm_num
        · rw [if_neg (by linarith), if_neg (by linarith), if_neg h]; ring
      rw [hq a ha2 (by linarith), hq b (by linarith) hb, hq x (by linarith) (by linarith)]
      by_cases hab : a = b
      · have hxa : x = a := by linarith
        rw [hxa, hab, min_self]
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hax.trans hxb) hab)
        let t := (x - a) / (b - a)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hx_eq : x = (1 - t) * a + t * b := by dsimp only [t]; field_simp [hpos.ne']; ring
        have hconc : (1 - t) * ((-3 + 6 * a - 5 * a ^ 2) / 32) +
            t * ((-3 + 6 * b - 5 * b ^ 2) / 32) ≤ (-3 + 6 * x - 5 * x ^ 2) / 32 := by
          rw [hx_eq]
          have hid : (-3 + 6 * ((1 - t) * a + t * b) - 5 * ((1 - t) * a + t * b) ^ 2) / 32 -
              ((1 - t) * ((-3 + 6 * a - 5 * a ^ 2) / 32) +
                t * ((-3 + 6 * b - 5 * b ^ 2) / 32)) =
              5 * t * (1 - t) * (a - b) ^ 2 / 32 := by ring
          have hnn : 0 ≤ 5 * t * (1 - t) * (a - b) ^ 2 / 32 := by
            have : 0 ≤ 1 - t := by linarith
            positivity
          linarith
        rcases le_total ((-3 + 6 * a - 5 * a ^ 2) / 32) ((-3 + 6 * b - 5 * b ^ 2) / 32) with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
  have hhalf : psi1 (1 / 2) = -5 / 128 := by unfold psi1 q2; norm_num
  split_ifs with hmid
  · rcases le_total x (1 / 2) with hx2' | hx2'
    · have h := hle_lo_hi lo (1 / 2) h0 hx1 hx2' (by norm_num) (Or.inl le_rfl)
      rw [hhalf] at h
      exact le_trans (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)) h
    · have h := hle_lo_hi (1 / 2) hi (by norm_num) hx2' hx2 h1 (Or.inr le_rfl)
      rw [hhalf] at h
      exact le_trans (le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))) h
  · have hcase : hi ≤ 1 / 2 ∨ 1 / 2 ≤ lo := by
      rcases le_or_gt hi (1 / 2) with h | h
      · exact Or.inl h
      · right; by_contra hlt; push Not at hlt; exact hmid ⟨hlt.le, h.le⟩
    exact (min_le_left _ _).trans (hle_lo_hi lo hi h0 hx1 hx2 h1 hcase)

lemma psi3_iv_ge {lo hi x : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    min (min (psi3 lo) (psi3 hi))
      (min (if lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi then -1 / 144 else psi3 lo)
           (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -1 / 128 else psi3 lo)) ≤ psi3 x := by
  have h13 : psi3 (1 / 3) = -1 / 144 := by unfold psi3 q2; norm_num
  have h12 : psi3 (1 / 2) = -1 / 128 := by unfold psi3 q2; norm_num
  have hp1 : ∀ z : ℝ, z ≤ 1 / 3 → psi3 z = -z ^ 2 / 16 := fun z hz => by
    unfold psi3 q2; rw [if_pos hz]; ring
  have hp2 : ∀ z : ℝ, 1 / 3 ≤ z → z ≤ 3 / 8 → psi3 z = z ^ 2 / 16 - (57 * z + 13) / 2304 := by
    intro z hz1 hz2; unfold psi3 q2
    by_cases h : z ≤ 1 / 3
    · have : z = 1 / 3 := le_antisymm h hz1
      subst this; norm_num
    · rw [if_neg h, if_pos hz2]; ring
  have hp3 : ∀ z : ℝ, 3 / 8 ≤ z → z ≤ 1 / 2 → psi3 z = z ^ 2 / 16 - (314 * z - 49) / 4608 := by
    intro z hz1 hz2; unfold psi3 q2
    by_cases h : z ≤ 3 / 8
    · have : z = 3 / 8 := le_antisymm h hz1
      subst this; norm_num
    · rw [if_neg (by linarith), if_neg h, if_pos hz2]; ring
  have hp4 : ∀ z : ℝ, 1 / 2 ≤ z → psi3 z = (-z ^ 2 + 6 * z - 3) / 32 := by
    intro z hz1; unfold psi3 q2
    by_cases h : z ≤ 1 / 2
    · have : z = 1 / 2 := le_antisymm h hz1
      subst this; norm_num
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg h]; ring
  have hdec1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 3 → psi3 b ≤ psi3 a := by
    intro a b ha hab hb
    rw [hp1 a (by linarith), hp1 b hb]
    nlinarith only [ha, hab]
  have hinc2 : ∀ a b : ℝ, 1 / 3 ≤ a → a ≤ b → b ≤ 3 / 8 → psi3 a ≤ psi3 b := by
    intro a b ha hab hb
    rw [hp2 a ha (by linarith), hp2 b (by linarith) hb]
    have hid : (b ^ 2 / 16 - (57 * b + 13) / 2304) - (a ^ 2 / 16 - (57 * a + 13) / 2304) =
        (b - a) * (144 * (a + b) - 57) / 2304 := by ring
    have hnn : 0 ≤ (b - a) * (144 * (a + b) - 57) / 2304 := by
      have h1 : 0 ≤ b - a := by linarith
      have h2 : 0 ≤ 144 * (a + b) - 57 := by linarith
      positivity
    linarith
  have hdec3 : ∀ a b : ℝ, 3 / 8 ≤ a → a ≤ b → b ≤ 1 / 2 → psi3 b ≤ psi3 a := by
    intro a b ha hab hb
    rw [hp3 a ha (by linarith), hp3 b (by linarith) hb]
    have hid : (a ^ 2 / 16 - (314 * a - 49) / 4608) - (b ^ 2 / 16 - (314 * b - 49) / 4608) =
        (b - a) * (314 - 288 * (a + b)) / 4608 := by ring
    have hnn : 0 ≤ (b - a) * (314 - 288 * (a + b)) / 4608 := by
      have h1 : 0 ≤ b - a := by linarith
      have h2 : 0 ≤ 314 - 288 * (a + b) := by linarith
      positivity
    linarith
  have hinc4 : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → psi3 a ≤ psi3 b := by
    intro a b ha hab hb
    rw [hp4 a ha, hp4 b (by linarith)]
    have hid : (-b ^ 2 + 6 * b - 3) / 32 - (-a ^ 2 + 6 * a - 3) / 32 =
        (b - a) * (6 - (a + b)) / 32 := by ring
    have hnn : 0 ≤ (b - a) * (6 - (a + b)) / 32 := by
      have h1 : 0 ≤ b - a := by linarith
      have h2 : 0 ≤ 6 - (a + b) := by linarith
      positivity
    linarith
  by_cases hx13 : x ≤ 1 / 3
  · by_cases hhi13 : hi ≤ 1 / 3
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hdec1 x hi (by linarith) hx2 hhi13)
    · have hc : lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi := ⟨by linarith, by linarith⟩
      have hge := hdec1 x (1 / 3) (by linarith) hx13 le_rfl
      rw [h13] at hge
      have hmin : min (min (psi3 lo) (psi3 hi))
          (min (if lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi then -1 / 144 else psi3 lo)
               (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -1 / 128 else psi3 lo)) ≤ -1 / 144 := by
        rw [if_pos hc]; exact (min_le_right _ _).trans (min_le_left _ _)
      exact hmin.trans hge
  · push Not at hx13
    by_cases hx38 : x ≤ 3 / 8
    · by_cases hlo13 : 1 / 3 ≤ lo
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hinc2 lo x hlo13 hx1 hx38)
      · have hc : lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi := ⟨by linarith, by linarith⟩
        have hge := hinc2 (1 / 3) x le_rfl hx13.le hx38
        rw [h13] at hge
        have hmin : min (min (psi3 lo) (psi3 hi))
            (min (if lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi then -1 / 144 else psi3 lo)
                 (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -1 / 128 else psi3 lo)) ≤ -1 / 144 := by
          rw [if_pos hc]; exact (min_le_right _ _).trans (min_le_left _ _)
        exact hmin.trans hge
    · push Not at hx38
      by_cases hx12 : x ≤ 1 / 2
      · by_cases hhi12 : hi ≤ 1 / 2
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hdec3 x hi hx38.le hx2 hhi12)
        · have hc : lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi := ⟨by linarith, by linarith⟩
          have hge := hdec3 x (1 / 2) hx38.le hx12 le_rfl
          rw [h12] at hge
          have hmin : min (min (psi3 lo) (psi3 hi))
              (min (if lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi then -1 / 144 else psi3 lo)
                   (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -1 / 128 else psi3 lo)) ≤ -1 / 128 := by
            rw [if_pos hc]; exact (min_le_right _ _).trans (min_le_right _ _)
          exact hmin.trans hge
      · push Not at hx12
        by_cases hlo12 : 1 / 2 ≤ lo
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hinc4 lo x hlo12 hx1 (by linarith))
        · have hc : lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi := ⟨by linarith, by linarith⟩
          have hge := hinc4 (1 / 2) x le_rfl hx12.le (by linarith)
          rw [h12] at hge
          have hmin : min (min (psi3 lo) (psi3 hi))
              (min (if lo ≤ 1 / 3 ∧ 1 / 3 ≤ hi then -1 / 144 else psi3 lo)
                   (if lo ≤ 1 / 2 ∧ 1 / 2 ≤ hi then -1 / 128 else psi3 lo)) ≤ -1 / 128 := by
            rw [if_pos hc]; exact (min_le_right _ _).trans (min_le_right _ _)
          exact hmin.trans hge

/-! ## Section 6: Cubic & Quartic Bounds (Lemmas L4 & L5) -/

lemma perm3_sq_le_frob (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (X.permanent) ^ 2 ≤ (4 / 81) * (frobNormSq X) ^ 3 := by
  let u0 := |X 0 0|; let u1 := |X 0 1|; let u2 := |X 0 2|
  let v0 := |X 1 0|; let v1 := |X 1 1|; let v2 := |X 1 2|
  let w0 := |X 2 0|; let w1 := |X 2 1|; let w2 := |X 2 2|
  let R0 := u0 ^ 2 + u1 ^ 2 + u2 ^ 2
  let R1 := v0 ^ 2 + v1 ^ 2 + v2 ^ 2
  let R2 := w0 ^ 2 + w1 ^ 2 + w2 ^ 2
  have hR_sum : R0 + R1 + R2 = frobNormSq X := by
    simp only [R0, R1, R2, u0, u1, u2, v0, v1, v2, w0, w1, w2, frobNormSq,
      Fin.sum_univ_three, sq_abs]
  have habs_le : |X.permanent| ≤
      u0 * (v1 * w2 + v2 * w1) + u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0) := by
    rw [permanent_fin3]
    calc |X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
            X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0 +
            X 0 2 * X 1 0 * X 2 1 + X 0 2 * X 1 1 * X 2 0|
        ≤ |X 0 0 * X 1 1 * X 2 2| + |X 0 0 * X 1 2 * X 2 1| +
          |X 0 1 * X 1 0 * X 2 2| + |X 0 1 * X 1 2 * X 2 0| +
          |X 0 2 * X 1 0 * X 2 1| + |X 0 2 * X 1 1 * X 2 0| := by
            linarith [abs_add_le (X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
              X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0 + X 0 2 * X 1 0 * X 2 1)
              (X 0 2 * X 1 1 * X 2 0),
              abs_add_le (X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
              X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0) (X 0 2 * X 1 0 * X 2 1),
              abs_add_le (X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1 +
              X 0 1 * X 1 0 * X 2 2) (X 0 1 * X 1 2 * X 2 0),
              abs_add_le (X 0 0 * X 1 1 * X 2 2 + X 0 0 * X 1 2 * X 2 1) (X 0 1 * X 1 0 * X 2 2),
              abs_add_le (X 0 0 * X 1 1 * X 2 2) (X 0 0 * X 1 2 * X 2 1)]
      _ = u0 * (v1 * w2 + v2 * w1) + u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0) := by
            simp only [abs_mul, u0, u1, u2, v0, v1, v2, w0, w1, w2]; ring
  have hcs1 : (u0 * (v1 * w2 + v2 * w1) + u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0)) ^ 2 ≤
      R0 * ((v1 * w2 + v2 * w1) ^ 2 + (v0 * w2 + v2 * w0) ^ 2 + (v0 * w1 + v1 * w0) ^ 2) := by
    have hid : R0 * ((v1 * w2 + v2 * w1) ^ 2 + (v0 * w2 + v2 * w0) ^ 2 + (v0 * w1 + v1 * w0) ^ 2) -
        (u0 * (v1 * w2 + v2 * w1) + u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0)) ^ 2 =
        (u0 * (v0 * w2 + v2 * w0) - u1 * (v1 * w2 + v2 * w1)) ^ 2 +
        (u0 * (v0 * w1 + v1 * w0) - u2 * (v1 * w2 + v2 * w1)) ^ 2 +
        (u1 * (v0 * w1 + v1 * w0) - u2 * (v0 * w2 + v2 * w0)) ^ 2 := by dsimp only [R0]; ring
    linarith [sq_nonneg (u0 * (v0 * w2 + v2 * w0) - u1 * (v1 * w2 + v2 * w1)),
      sq_nonneg (u0 * (v0 * w1 + v1 * w0) - u2 * (v1 * w2 + v2 * w1)),
      sq_nonneg (u1 * (v0 * w1 + v1 * w0) - u2 * (v0 * w2 + v2 * w0))]
  have hstar : (v1 * w2 + v2 * w1) ^ 2 + (v0 * w2 + v2 * w0) ^ 2 + (v0 * w1 + v1 * w0) ^ 2 ≤
      4 / 3 * R1 * R2 := by
    have hid : (v1 * w2 + v2 * w1) ^ 2 + (v0 * w2 + v2 * w0) ^ 2 + (v0 * w1 + v1 * w0) ^ 2 =
        R1 * R2 + (v0 * w0 + v1 * w1 + v2 * w2) ^ 2 / 3 -
        2 / 3 * ((v0 * w0 - v1 * w1) ^ 2 + (v0 * w0 - v2 * w2) ^ 2 + (v1 * w1 - v2 * w2) ^ 2) := by
      dsimp only [R1, R2]; ring
    have hvw : (v0 * w0 + v1 * w1 + v2 * w2) ^ 2 ≤ R1 * R2 := by
      have hid2 : R1 * R2 - (v0 * w0 + v1 * w1 + v2 * w2) ^ 2 =
          (v0 * w1 - v1 * w0) ^ 2 + (v0 * w2 - v2 * w0) ^ 2 + (v1 * w2 - v2 * w1) ^ 2 := by
        dsimp only [R1, R2]; ring
      linarith [sq_nonneg (v0 * w1 - v1 * w0), sq_nonneg (v0 * w2 - v2 * w0),
        sq_nonneg (v1 * w2 - v2 * w1)]
    linarith [sq_nonneg (v0 * w0 - v1 * w1), sq_nonneg (v0 * w0 - v2 * w2),
      sq_nonneg (v1 * w1 - v2 * w2)]
  have hR0_nn : 0 ≤ R0 := by dsimp only [R0]; positivity
  have hR1_nn : 0 ≤ R1 := by dsimp only [R1]; positivity
  have hR2_nn : 0 ≤ R2 := by dsimp only [R2]; positivity
  have hamgm : 27 * (R0 * R1 * R2) ≤ (R0 + R1 + R2) ^ 3 := by
    have h_exact : (R0 + R1 + R2) ^ 3 - 27 * (R0 * R1 * R2) =
        (R0 + R1 + R2) * ((R0 - R1) ^ 2 + (R0 - R2) ^ 2 + (R1 - R2) ^ 2) / 2 +
        3 * (R0 * (R1 - R2) ^ 2 + R1 * (R0 - R2) ^ 2 + R2 * (R0 - R1) ^ 2) := by ring
    have hnn : 0 ≤ (R0 + R1 + R2) * ((R0 - R1) ^ 2 + (R0 - R2) ^ 2 + (R1 - R2) ^ 2) / 2 +
        3 * (R0 * (R1 - R2) ^ 2 + R1 * (R0 - R2) ^ 2 + R2 * (R0 - R1) ^ 2) := by positivity
    linarith
  have hper_sq : (X.permanent) ^ 2 ≤ (4 / 3) * (R0 * R1 * R2) := by
    have h1 : (X.permanent) ^ 2 = |X.permanent| ^ 2 := (sq_abs _).symm
    rw [h1]
    have h2 : |X.permanent| ^ 2 ≤
        (u0 * (v1 * w2 + v2 * w1) + u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg X.permanent) habs_le 2
    have h3 : R0 * ((v1 * w2 + v2 * w1) ^ 2 + (v0 * w2 + v2 * w0) ^ 2 + (v0 * w1 + v1 * w0) ^ 2) ≤
        R0 * (4 / 3 * R1 * R2) := mul_le_mul_of_nonneg_left hstar hR0_nn
    have h4 : R0 * (4 / 3 * R1 * R2) = 4 / 3 * (R0 * R1 * R2) := by ring
    exact le_trans h2 (le_trans hcs1 (h4 ▸ h3))
  rw [← hR_sum]; linarith only [hper_sq, hamgm]

lemma perm3_lower_row_cs {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Y := walshBlock A
    let Z := Y * Yᵀ
    let s := frobNormSq Y
    let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    (s ^ 2 - s) / 24 + K / 12 ≤ (1 / 4) * Y.permanent := by
  intro Y Z s K
  have hrow_cs : ∀ i : Fin 4,
      (∑ j : Fin 4, (A i j) ^ 2) ^ 2 ≤ ∑ j : Fin 4, (A i j) ^ 3 := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j) * A i j)
    have hL : (∑ j : Fin 4, Real.sqrt (A i j) * (Real.sqrt (A i j) * A i j)) =
        ∑ j : Fin 4, (A i j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hA.nonneg i j), sq]
    have hR1 : (∑ j : Fin 4, (Real.sqrt (A i j)) ^ 2) = 1 := by
      have : (∑ j : Fin 4, (Real.sqrt (A i j)) ^ 2) = ∑ j : Fin 4, A i j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hA.nonneg i j)
      rw [this, hA.row_sum i]
    have hR2 : (∑ j : Fin 4, (Real.sqrt (A i j) * A i j) ^ 2) = ∑ j : Fin 4, (A i j) ^ 3 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hA.nonneg i j)]; ring
    rw [hL, hR1, hR2, one_mul] at h; exact h
  have hsum_cs : ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) ^ 2 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 :=
    Finset.sum_le_sum fun i _ => hrow_cs i
  have hLHS : ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) ^ 2 = (1 + s) ^ 2 / 4 + K / 2 := by
    have hAeq : A = H4 * blockDiag1 Y * H4 := A_eq_H4_blockDiag1 hA
    rw [hAeq]
    have h := sum_row_sq_sq_eq Y
    dsimp only [K, Z, s] at h ⊢; linarith
  have hRHS : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 3 =
      1 / 4 + 3 / 4 * s + 6 * ((1 / 4) * Y.permanent) := by
    rw [perm3_eq_sum_cubes Y]
    set E := H4 * blockDiag0 Y * H4
    have hAE : ∀ i j : Fin 4, A i j = 1 / 4 + E i j := fun i j => by
      have h1 : A - J_mat 4 = E := A_sub_J4_eq_H4_blockDiag0 hA
      have h2 := congr_fun (congr_fun h1 i) j
      simp only [Matrix.sub_apply, J_mat_apply] at h2; linarith
    have hE1 : ∑ i : Fin 4, ∑ j : Fin 4, E i j = 0 := by
      dsimp only [E]; rw [← A_sub_J4_eq_H4_blockDiag0 hA]
      exact Finset.sum_eq_zero fun i _ => hA.sub_J_mat_row_sum (by norm_num) i
    have hE2 : ∑ i : Fin 4, ∑ j : Fin 4, (E i j) ^ 2 = s := by
      dsimp only [E]; rw [← A_sub_J4_eq_H4_blockDiag0 hA]; exact frobNormSq_sub_J4_eq_walsh hA
    simp_rw [hAE]
    have hexp : ∑ i : Fin 4, ∑ j : Fin 4, (1 / 4 + E i j) ^ 3 =
        (∑ i : Fin 4, ∑ j : Fin 4, (1 / 64 : ℝ)) +
        (3 / 16) * (∑ i : Fin 4, ∑ j : Fin 4, E i j) +
        (3 / 4) * (∑ i : Fin 4, ∑ j : Fin 4, (E i j) ^ 2) +
        (∑ i : Fin 4, ∑ j : Fin 4, (E i j) ^ 3) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hexp, hE1, hE2]; simp only [Fin.sum_univ_four]; ring
  rw [hLHS, hRHS] at hsum_cs; linarith

lemma sum_sq_mul_sq_le_orthog (u0 u1 u2 v0 v1 v2 : ℝ) :
    u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2 + u2 ^ 2 * v2 ^ 2 ≤
      ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) +
        (u0 * v0 + u1 * v1 + u2 * v2) ^ 2) / 2 := by
  let p0 := u0 * v0; let p1 := u1 * v1; let p2 := u2 * v2
  let P := max p0 0 + max p1 0 + max p2 0
  let N := max (-p0) 0 + max (-p1) 0 + max (-p2) 0
  have hPN_sub : P - N = p0 + p1 + p2 := by
    have h : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    dsimp only [P, N]; linarith [h p0, h p1, h p2]
  have hPN_add : P + N = |p0| + |p1| + |p2| := by
    have h : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    dsimp only [P, N]; linarith [h p0, h p1, h p2]
  have hsum_le_PN : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ P ^ 2 + N ^ 2 := by
    have hsq : ∀ x : ℝ, x ^ 2 = (max x 0) ^ 2 + (max (-x) 0) ^ 2 := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hm : ∀ x : ℝ, 0 ≤ max x 0 := fun x => le_max_right x 0
    have hdiff : P ^ 2 + N ^ 2 - (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) =
        2 * (max p0 0 * max p1 0 + max p0 0 * max p2 0 + max p1 0 * max p2 0 +
          max (-p0) 0 * max (-p1) 0 + max (-p0) 0 * max (-p2) 0 + max (-p1) 0 * max (-p2) 0) := by
      dsimp only [P, N]; linarith [hsq p0, hsq p1, hsq p2]
    have hnn : 0 ≤ max p0 0 * max p1 0 + max p0 0 * max p2 0 + max p1 0 * max p2 0 +
        max (-p0) 0 * max (-p1) 0 + max (-p0) 0 * max (-p2) 0 + max (-p1) 0 * max (-p2) 0 := by
      have := hm p0; have := hm p1; have := hm p2
      have := hm (-p0); have := hm (-p1); have := hm (-p2)
      positivity
    linarith
  have hcs : (|p0| + |p1| + |p2|) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
    have hp : |p0| = |u0| * |v0| ∧ |p1| = |u1| * |v1| ∧ |p2| = |u2| * |v2| :=
      ⟨abs_mul _ _, abs_mul _ _, abs_mul _ _⟩
    rw [hp.1, hp.2.1, hp.2.2]
    have hid : (|u0| ^ 2 + |u1| ^ 2 + |u2| ^ 2) * (|v0| ^ 2 + |v1| ^ 2 + |v2| ^ 2) -
        (|u0| * |v0| + |u1| * |v1| + |u2| * |v2|) ^ 2 =
        (|u0| * |v1| - |u1| * |v0|) ^ 2 + (|u0| * |v2| - |u2| * |v0|) ^ 2 +
        (|u1| * |v2| - |u2| * |v1|) ^ 2 := by ring
    simp only [sq_abs] at hid
    linarith [sq_nonneg (|u0| * |v1| - |u1| * |v0|),
      sq_nonneg (|u0| * |v2| - |u2| * |v0|), sq_nonneg (|u1| * |v2| - |u2| * |v1|)]
  have hpar : P ^ 2 + N ^ 2 = ((P + N) ^ 2 + (P - N) ^ 2) / 2 := by ring
  have hgoal : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 = u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2 + u2 ^ 2 * v2 ^ 2 := by
    dsimp only [p0, p1, p2]; ring
  rw [hPN_add, hPN_sub] at hpar
  linarith [hsum_le_PN, hcs, hpar, hgoal]

lemma Qcol_le_orthog (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    let Z := Y * Yᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    Qcol Y ≤ (a * b + a * c + b * c) / 2 + K / 4 := by
  intro Z a b c K
  have h01 := sum_sq_mul_sq_le_orthog (Y 0 0) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 1) (Y 1 2)
  have h02 := sum_sq_mul_sq_le_orthog (Y 0 0) (Y 0 1) (Y 0 2) (Y 2 0) (Y 2 1) (Y 2 2)
  have h12 := sum_sq_mul_sq_le_orthog (Y 1 0) (Y 1 1) (Y 1 2) (Y 2 0) (Y 2 1) (Y 2 2)
  have hQ : Qcol Y =
      ((Y 0 0)^2 * (Y 1 0)^2 + (Y 0 1)^2 * (Y 1 1)^2 + (Y 0 2)^2 * (Y 1 2)^2) +
      ((Y 0 0)^2 * (Y 2 0)^2 + (Y 0 1)^2 * (Y 2 1)^2 + (Y 0 2)^2 * (Y 2 2)^2) +
      ((Y 1 0)^2 * (Y 2 0)^2 + (Y 1 1)^2 * (Y 2 1)^2 + (Y 1 2)^2 * (Y 2 2)^2) := by
    simp only [Qcol, Fin.sum_univ_three]; ring
  have hZ : a = (Y 0 0)^2 + (Y 0 1)^2 + (Y 0 2)^2 ∧
      b = (Y 1 0)^2 + (Y 1 1)^2 + (Y 1 2)^2 ∧
      c = (Y 2 0)^2 + (Y 2 1)^2 + (Y 2 2)^2 ∧
      Z 0 1 = Y 0 0 * Y 1 0 + Y 0 1 * Y 1 1 + Y 0 2 * Y 1 2 ∧
      Z 0 2 = Y 0 0 * Y 2 0 + Y 0 1 * Y 2 1 + Y 0 2 * Y 2 2 ∧
      Z 1 2 = Y 1 0 * Y 2 0 + Y 1 1 * Y 2 1 + Y 1 2 * Y 2 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [a, b, c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  rw [hQ]; dsimp only [K]
  rw [hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2]
  linarith

lemma Qrow_le_third_D (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    let Z := Y * Yᵀ
    Qrow Y ≤ ((Z 0 0) ^ 2 + (Z 1 1) ^ 2 + (Z 2 2) ^ 2) / 3 := by
  intro Z
  have hrow : ∀ i : Fin 3,
      (Y i 0)^2 * (Y i 1)^2 + (Y i 0)^2 * (Y i 2)^2 + (Y i 1)^2 * (Y i 2)^2 ≤ (Z i i)^2 / 3 := by
    intro i
    have hZi : Z i i = (Y i 0)^2 + (Y i 1)^2 + (Y i 2)^2 := by
      simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
    rw [hZi]
    have hid : ((Y i 0)^2 + (Y i 1)^2 + (Y i 2)^2)^2 -
        3 * ((Y i 0)^2 * (Y i 1)^2 + (Y i 0)^2 * (Y i 2)^2 + (Y i 1)^2 * (Y i 2)^2) =
        (((Y i 0)^2 - (Y i 1)^2)^2 + ((Y i 0)^2 - (Y i 2)^2)^2 + ((Y i 1)^2 - (Y i 2)^2)^2) / 2 := by
      ring
    linarith [sq_nonneg ((Y i 0)^2 - (Y i 1)^2), sq_nonneg ((Y i 0)^2 - (Y i 2)^2),
      sq_nonneg ((Y i 1)^2 - (Y i 2)^2)]
  simp only [Qrow, Fin.sum_univ_three]; linarith [hrow 0, hrow 1, hrow 2]

lemma frobNormSq_mul_transpose_comm (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNormSq (Yᵀ * Y) = frobNormSq (Y * Yᵀ) := by
  simp only [frobNormSq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring

lemma Qcol_le_third_u (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qcol Y ≤ frobNormSq (Y * Yᵀ) / 3 := by
  have h1 : Qcol Y = Qrow Yᵀ := by simp only [Qcol, Qrow, Matrix.transpose_apply, Fin.sum_univ_three]
  have h2 := Qrow_le_third_D Yᵀ
  have h3 : ((Yᵀ * Yᵀᵀ) 0 0) ^ 2 + ((Yᵀ * Yᵀᵀ) 1 1) ^ 2 + ((Yᵀ * Yᵀᵀ) 2 2) ^ 2 ≤
      frobNormSq (Yᵀ * Y) := by
    rw [Matrix.transpose_transpose]; simp only [frobNormSq, Fin.sum_univ_three]
    linarith [sq_nonneg ((Yᵀ * Y) 0 1), sq_nonneg ((Yᵀ * Y) 0 2), sq_nonneg ((Yᵀ * Y) 1 0),
      sq_nonneg ((Yᵀ * Y) 1 2), sq_nonneg ((Yᵀ * Y) 2 0), sq_nonneg ((Yᵀ * Y) 2 1)]
  rw [h1, ← frobNormSq_mul_transpose_comm]; linarith

lemma Qmat_le_for_ball (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Qmat Y ≤ (7 / 36) * (frobNormSq Y) ^ 2 + (1 / 4) * frobNormSq (Y * Yᵀ) := by
  set Z := Y * Yᵀ
  set a := Z 0 0; set b := Z 1 1; set c := Z 2 2
  set D := a ^ 2 + b ^ 2 + c ^ 2
  set K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
  have hs : frobNormSq Y = a + b + c := by
    simp [frobNormSq, a, b, c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hu : frobNormSq Z = D + K := by
    have hsym10 : Z 1 0 = Z 0 1 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym20 : Z 2 0 = Z 0 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym21 : Z 2 1 = Z 1 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simp only [frobNormSq, D, K, a, b, c, Fin.sum_univ_three, hsym10, hsym20, hsym21]; ring
  have hQr := Qrow_le_third_D Y
  have hQc := Qcol_le_orthog Y
  have hD_ge : (a + b + c) ^ 2 / 3 ≤ D := by
    have : 3 * D - (a + b + c) ^ 2 = (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by
      dsimp only [D]; ring
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hQ : Qmat Y = Qrow Y + Qcol Y := rfl
  rw [hQ, hs, hu]
  have hab : a * b + a * c + b * c = ((a + b + c) ^ 2 - D) / 2 := by dsimp only [D]; ring
  dsimp only [D, K] at hQr hQc hD_ge hab ⊢
  linarith

lemma col_sq_norm_le_Cmax (Y : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : 6 * frobNormSq (Y * Yᵀ) - 2 * (frobNormSq Y) ^ 2 ≤ r ^ 2) (j : Fin 3) :
    (∑ i : Fin 3, (Y i j) ^ 2) ≤ (frobNormSq Y + r) / 3 := by
  set C : Fin 3 → ℝ := fun k => ∑ i : Fin 3, (Y i k) ^ 2
  have hsumC : C 0 + C 1 + C 2 = frobNormSq Y := by
    simp only [C, frobNormSq, Fin.sum_univ_three]; ring
  have hsqC : (C 0) ^ 2 + (C 1) ^ 2 + (C 2) ^ 2 ≤ frobNormSq (Y * Yᵀ) := by
    rw [← frobNormSq_mul_transpose_comm]
    have hCdiag : ∀ k : Fin 3, C k = (Yᵀ * Y) k k := fun k => by
      simp [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
    rw [hCdiag 0, hCdiag 1, hCdiag 2]
    simp only [frobNormSq, Fin.sum_univ_three]
    linarith [sq_nonneg ((Yᵀ * Y) 0 1), sq_nonneg ((Yᵀ * Y) 0 2), sq_nonneg ((Yᵀ * Y) 1 0),
      sq_nonneg ((Yᵀ * Y) 1 2), sq_nonneg ((Yᵀ * Y) 2 0), sq_nonneg ((Yᵀ * Y) 2 1)]
  have hquad : (3 * C j - frobNormSq Y) ^ 2 ≤ 6 * frobNormSq (Y * Yᵀ) - 2 * (frobNormSq Y) ^ 2 := by
    fin_cases j
    · have hid : 6 * ((C 0)^2 + (C 1)^2 + (C 2)^2) - 2 * (C 0 + C 1 + C 2)^2 -
          (3 * C 0 - (C 0 + C 1 + C 2))^2 = 3 * (C 1 - C 2)^2 := by ring
      change (3 * C 0 - frobNormSq Y) ^ 2 ≤ _
      rw [← hsumC]; linarith [sq_nonneg (C 1 - C 2)]
    · have hid : 6 * ((C 0)^2 + (C 1)^2 + (C 2)^2) - 2 * (C 0 + C 1 + C 2)^2 -
          (3 * C 1 - (C 0 + C 1 + C 2))^2 = 3 * (C 0 - C 2)^2 := by ring
      change (3 * C 1 - frobNormSq Y) ^ 2 ≤ _
      rw [← hsumC]; linarith [sq_nonneg (C 0 - C 2)]
    · have hid : 6 * ((C 0)^2 + (C 1)^2 + (C 2)^2) - 2 * (C 0 + C 1 + C 2)^2 -
          (3 * C 2 - (C 0 + C 1 + C 2))^2 = 3 * (C 0 - C 1)^2 := by ring
      change (3 * C 2 - frobNormSq Y) ^ 2 ≤ _
      rw [← hsumC]; linarith [sq_nonneg (C 0 - C 1)]
  nlinarith

/-! ## Section 7: Newton-Coupled `P(Z)` and Abel-Summation `T_off` (Lemmas L7 & L8) -/

lemma per_AAT_le_newton {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Y := walshBlock A
    let Z := Y * Yᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let d := Z 0 1; let e := Z 0 2; let f := Z 1 2
    let s := a + b + c
    let u := frobNormSq Z
    (A * Aᵀ).permanent ≤
      3 / 32 + u / 16 + (3 * u ^ 2 - (s ^ 2 - u) ^ 2) / 32 + (1 + s) / 4 * Z.det +
      ((c / 2 - 3 / 4 * (a ^ 2 + b ^ 2)) * d ^ 2 +
       (b / 2 - 3 / 4 * (a ^ 2 + c ^ 2)) * e ^ 2 +
       (a / 2 - 3 / 4 * (b ^ 2 + c ^ 2)) * f ^ 2) := by
  intro Y Z a b c d e f s u
  rw [AAT_eq_H4_blockDiag1 hA, perm_H4_blockDiag1 Z]
  have hsym10 : Z 1 0 = d := by simp [Z, d, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsym20 : Z 2 0 = e := by simp [Z, e, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsym21 : Z 2 1 = f := by simp [Z, f, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hZT : Zᵀ = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsym10, hsym20, hsym21, d, e, f]
  have hdiff :
      (3 / 32 + u / 16 + (3 * u ^ 2 - (s ^ 2 - u) ^ 2) / 32 + (1 + s) / 4 * Z.det +
        ((c / 2 - 3 / 4 * (a ^ 2 + b ^ 2)) * d ^ 2 +
         (b / 2 - 3 / 4 * (a ^ 2 + c ^ 2)) * e ^ 2 +
         (a / 2 - 3 / 4 * (b ^ 2 + c ^ 2)) * f ^ 2)) -
      (3 / 32 + (1 / 16) * frobNormSq Z + (1 / 4) * Z.permanent +
        (1 / 32) * (frobNormSq Z) ^ 2 + (1 / 16) * frobNormSq (Z * Zᵀ) - (3 / 8) * Qmat Z) =
      (3 / 4) * (d ^ 2 * e ^ 2 + d ^ 2 * f ^ 2 + e ^ 2 * f ^ 2) := by
    rw [hZT, Matrix.det_fin_three, permanent_fin3]
    simp only [u, s, Qmat, Qrow, Qcol, frobNormSq, Matrix.mul_apply, Fin.sum_univ_three,
      hsym10, hsym20, hsym21]
    dsimp only [a, b, c, d, e, f]
    ring
  have hnn : 0 ≤ (3 / 4 : ℝ) * (d ^ 2 * e ^ 2 + d ^ 2 * f ^ 2 + e ^ 2 * f ^ 2) := by positivity
  linarith

lemma abel_sum3_le {w1 w2 w3 U1 U2 x1 x2 x3 Slo Shi : ℝ}
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2)
    (_hx1a : 0 ≤ x1) (hx1b : x1 ≤ U1)
    (hx2a : 0 ≤ x2) (hx2b : x2 ≤ U2)
    (hx3a : 0 ≤ x3)
    (hSlo : Slo ≤ x1 + x2 + x3) (hShi : x1 + x2 + x3 ≤ Shi) :
    w1 * x1 + w2 * x2 + w3 * x3 ≤
      (w1 - w2) * min U1 Shi + (w2 - w3) * min (U1 + U2) Shi +
        w3 * (if 0 ≤ w3 then Shi else Slo) := by
  have hid : w1 * x1 + w2 * x2 + w3 * x3 =
      (w1 - w2) * x1 + (w2 - w3) * (x1 + x2) + w3 * (x1 + x2 + x3) := by ring
  rw [hid]
  have h1 : x1 ≤ min U1 Shi := le_min hx1b (by linarith)
  have h2 : x1 + x2 ≤ min (U1 + U2) Shi := le_min (by linarith) (by linarith)
  have h3 : w3 * (x1 + x2 + x3) ≤ w3 * (if 0 ≤ w3 then Shi else Slo) := by
    split_ifs with hw3
    · exact mul_le_mul_of_nonneg_left hShi hw3
    · push Not at hw3; exact mul_le_mul_of_nonpos_left hSlo hw3.le
  nlinarith

lemma abel_sum3_slope_le {w1 w2 w3 U1 U2 x1 x2 x3 S0 : ℝ}
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2)
    (_hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2)
    (_hx1a : 0 ≤ x1) (hx1b : x1 ≤ U1)
    (hx2a : 0 ≤ x2) (hx2b : x2 ≤ U2)
    (hx3a : 0 ≤ x3)
    (hS0 : S0 ≤ x1 + x2 + x3) :
    w1 * x1 + w2 * x2 + w3 * x3 ≤
      ((w1 - w2) * min U1 S0 + (w2 - w3) * min (U1 + U2) S0 + w3 * S0) +
      (if U1 + U2 ≤ S0 then w3 else if U1 ≤ S0 then w2 else w1) * (x1 + x2 + x3 - S0) := by
  set S := x1 + x2 + x3
  have h1 : w1 * x1 + w2 * x2 + w3 * x3 ≤
      (w1 - w2) * min U1 S + (w2 - w3) * min (U1 + U2) S + w3 * S := by
    have hid : w1 * x1 + w2 * x2 + w3 * x3 = (w1 - w2) * x1 + (w2 - w3) * (x1 + x2) + w3 * S := by
      dsimp only [S]; ring
    rw [hid]
    have ha : x1 ≤ min U1 S := le_min hx1b (by dsimp only [S]; linarith)
    have hb : x1 + x2 ≤ min (U1 + U2) S := le_min (by linarith) (by dsimp only [S]; linarith)
    nlinarith
  have hmin1 : min U1 S - min U1 S0 ≤ S - S0 := by
    rcases le_total U1 S0 with h | h
    · rw [min_eq_left (h.trans hS0), min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [min_le_right U1 S]
  have hmin2 : min (U1 + U2) S - min (U1 + U2) S0 ≤ S - S0 := by
    rcases le_total (U1 + U2) S0 with h | h
    · rw [min_eq_left (h.trans hS0), min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [min_le_right (U1 + U2) S]
  split_ifs with h12 h10
  · rw [min_eq_left (h12.trans hS0), min_eq_left ((by linarith : U1 ≤ S0).trans hS0)] at h1
    rw [min_eq_left h12, min_eq_left (by linarith : U1 ≤ S0)]
    linarith
  · rw [min_eq_left (h10.trans hS0)] at h1
    rw [min_eq_left h10]
    nlinarith only [h1, hmin2, hw23]
  · nlinarith only [h1, hmin1, hmin2, hw12, hw23]

/-! ## Section 8: Combined Lower Bounds `L0`, `L1`, `L3` on `per(A)` -/

lemma perA_ge_L0 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Y := walshBlock A
    let Z := Y * Yᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let s := a + b + c
    let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    3 / 32 + (s - s ^ 2) / 48 + psi0 a + psi0 b + psi0 c + (5 / 96) * K ≤ A.permanent := by
  intro Y Z a b c s K
  have hper := perm_H4_blockDiag1 Y
  rw [← A_eq_H4_blockDiag1 hA] at hper
  have hcub := perm3_lower_row_cs hA
  have hQc := Qcol_le_orthog Y
  have hQr : Qrow Y ≤ q2 a + q2 b + q2 c := by
    have hrow_q : ∀ i : Fin 3,
        (Y i 0)^2 * (Y i 1)^2 + (Y i 0)^2 * (Y i 2)^2 + (Y i 1)^2 * (Y i 2)^2 ≤ q2 (Z i i) := by
      intro i
      have hZi : Z i i = (Y i 0)^2 + (Y i 1)^2 + (Y i 2)^2 := by
        simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
      have h := quartic_3vec_le_q2 (abs_nonneg (Y i 0)) (abs_nonneg (Y i 1))
        (abs_nonneg (Y i 2)) (walsh_l1_row hA i)
      rw [hZi]; simpa only [sq_abs] using h
    simp only [Qrow, Fin.sum_univ_three]; linarith [hrow_q 0, hrow_q 1, hrow_q 2]
  have hs_eq : frobNormSq Y = s := by
    simp [frobNormSq, s, a, b, c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hu_eq : frobNormSq Z = a ^ 2 + b ^ 2 + c ^ 2 + K := by
    have hsym10 : Z 1 0 = Z 0 1 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym20 : Z 2 0 = Z 0 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym21 : Z 2 1 = Z 1 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simp only [frobNormSq, K, a, b, c, Fin.sum_univ_three, hsym10, hsym20, hsym21]; ring
  rw [hper, hs_eq, hu_eq]
  unfold Qmat psi0
  dsimp only [s, K, Z] at hcub hQc hQr ⊢
  rw [hs_eq] at hcub
  linarith [show a * b + a * c + b * c = (s ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) / 2 by dsimp only [s]; ring]

lemma perA_ge_L1 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) :
    let Y := walshBlock A
    let Z := Y * Yᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let s := a + b + c
    let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    3 / 32 + s / 48 + (7 / 96) * s ^ 2 + psi1 a + psi1 b + psi1 c + (1 / 48) * K ≤ A.permanent := by
  intro Y Z a b c s K
  have hper := perm_H4_blockDiag1 Y
  rw [← A_eq_H4_blockDiag1 hA] at hper
  have hcub := perm3_lower_row_cs hA
  have hQc := Qcol_le_third_u Y
  have hQr : Qrow Y ≤ q2 a + q2 b + q2 c := by
    have hrow_q : ∀ i : Fin 3,
        (Y i 0)^2 * (Y i 1)^2 + (Y i 0)^2 * (Y i 2)^2 + (Y i 1)^2 * (Y i 2)^2 ≤ q2 (Z i i) := by
      intro i
      have hZi : Z i i = (Y i 0)^2 + (Y i 1)^2 + (Y i 2)^2 := by
        simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
      have h := quartic_3vec_le_q2 (abs_nonneg (Y i 0)) (abs_nonneg (Y i 1))
        (abs_nonneg (Y i 2)) (walsh_l1_row hA i)
      rw [hZi]; simpa only [sq_abs] using h
    simp only [Qrow, Fin.sum_univ_three]; linarith [hrow_q 0, hrow_q 1, hrow_q 2]
  have hs_eq : frobNormSq Y = s := by
    simp [frobNormSq, s, a, b, c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hu_eq : frobNormSq Z = a ^ 2 + b ^ 2 + c ^ 2 + K := by
    have hsym10 : Z 1 0 = Z 0 1 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym20 : Z 2 0 = Z 0 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym21 : Z 2 1 = Z 1 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simp only [frobNormSq, K, a, b, c, Fin.sum_univ_three, hsym10, hsym20, hsym21]; ring
  rw [hper, hs_eq, hu_eq]
  unfold Qmat psi1
  dsimp only [s, K, Z] at hcub hQc hQr ⊢
  rw [hs_eq] at hcub; rw [hu_eq] at hQc
  linarith

lemma perA_ge_L3 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A) {qcolHi : ℝ}
    (hqcol : q2 (∑ i : Fin 3, (walshBlock A i 0) ^ 2) +
             q2 (∑ i : Fin 3, (walshBlock A i 1) ^ 2) +
             q2 (∑ i : Fin 3, (walshBlock A i 2) ^ 2) ≤ qcolHi) :
    let Y := walshBlock A
    let Z := Y * Yᵀ
    let a := Z 0 0; let b := Z 1 1; let c := Z 2 2
    let s := a + b + c
    let K := 2 * ((Z 0 1) ^ 2 + (Z 0 2) ^ 2 + (Z 1 2) ^ 2)
    3 / 32 + s / 48 + (7 / 96) * s ^ 2 + psi3 a + psi3 b + psi3 c + (7 / 48) * K -
      (3 / 8) * qcolHi ≤ A.permanent := by
  intro Y Z a b c s K
  have hper := perm_H4_blockDiag1 Y
  rw [← A_eq_H4_blockDiag1 hA] at hper
  have hcub := perm3_lower_row_cs hA
  have hQr : Qrow Y ≤ q2 a + q2 b + q2 c := by
    have hrow_q : ∀ i : Fin 3,
        (Y i 0)^2 * (Y i 1)^2 + (Y i 0)^2 * (Y i 2)^2 + (Y i 1)^2 * (Y i 2)^2 ≤ q2 (Z i i) := by
      intro i
      have hZi : Z i i = (Y i 0)^2 + (Y i 1)^2 + (Y i 2)^2 := by
        simp [Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
      have h := quartic_3vec_le_q2 (abs_nonneg (Y i 0)) (abs_nonneg (Y i 1))
        (abs_nonneg (Y i 2)) (walsh_l1_row hA i)
      rw [hZi]; simpa only [sq_abs] using h
    simp only [Qrow, Fin.sum_univ_three]; linarith [hrow_q 0, hrow_q 1, hrow_q 2]
  have hQc : Qcol Y ≤ qcolHi := by
    have hcol_q : ∀ j : Fin 3,
        (Y 0 j)^2 * (Y 1 j)^2 + (Y 0 j)^2 * (Y 2 j)^2 + (Y 1 j)^2 * (Y 2 j)^2 ≤
        q2 (∑ i : Fin 3, (Y i j) ^ 2) := by
      intro j
      have hCj : (∑ i : Fin 3, (Y i j) ^ 2) = (Y 0 j)^2 + (Y 1 j)^2 + (Y 2 j)^2 := by
        simp [Fin.sum_univ_three]
      have h := quartic_3vec_le_q2 (abs_nonneg (Y 0 j)) (abs_nonneg (Y 1 j))
        (abs_nonneg (Y 2 j)) (walsh_l1_col hA j)
      rw [hCj]; simpa only [sq_abs] using h
    simp only [Qcol, Fin.sum_univ_three]; linarith [hcol_q 0, hcol_q 1, hcol_q 2, hqcol]
  have hs_eq : frobNormSq Y = s := by
    simp [frobNormSq, s, a, b, c, Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq]
  have hu_eq : frobNormSq Z = a ^ 2 + b ^ 2 + c ^ 2 + K := by
    have hsym10 : Z 1 0 = Z 0 1 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym20 : Z 2 0 = Z 0 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hsym21 : Z 2 1 = Z 1 2 := by simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simp only [frobNormSq, K, a, b, c, Fin.sum_univ_three, hsym10, hsym20, hsym21]; ring
  rw [hper, hs_eq, hu_eq]
  unfold Qmat psi3
  dsimp only [s, K, Z] at hcub hQr ⊢
  rw [hs_eq] at hcub
  linarith

/-! ## Section 9: Complete Zero-Rook Analytic Ball `0 < s ≤ 1/4` (Lemma L9) -/

theorem order4_ball_strict {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDoublyStochastic A)
    (hpos : 0 < frobNormSq (A - J_mat 4)) (hle : frobNormSq (A - J_mat 4) ≤ 1 / 4) :
    3 * (A * Aᵀ).permanent < 32 * A.permanent ^ 2 := by
  set Y := walshBlock A
  set Z := Y * Yᵀ
  set s := frobNormSq Y
  set u := frobNormSq Z
  have hs_eq : s = frobNormSq (A - J_mat 4) := (frobNormSq_sub_J4_eq_walsh hA).symm
  have hs_pos : 0 < s := hs_eq ▸ hpos
  have hs_le : s ≤ 1 / 4 := hs_eq ▸ hle
  set t := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs_pos.le
  have ht_le : t ≤ 1 / 2 := by nlinarith only [ht_pos, ht2, hs_le]
  obtain ⟨l0, l1, l2, h00, _h01, h10, _h11, h20, _h21, htr, hfu, _⟩ := walshZ_exists_eigs hA
  have htr_s : Z.trace = s := by
    simp [s, frobNormSq, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, sq]
  have hs_l : s = l0 + l1 + l2 := htr_s ▸ htr
  have hu_nn : 0 ≤ u := frobNormSq_nonneg Z
  have hu_le_s2 : u ≤ s ^ 2 := by
    have hdiff : s ^ 2 - u = 2 * (l0 * l1 + l0 * l2 + l1 * l2) := by
      dsimp only [u]; rw [hfu, hs_l]; ring
    have hnn : 0 ≤ l0 * l1 + l0 * l2 + l1 * l2 := by positivity
    linarith only [hdiff, hnn]
  have hs2_t4 : s ^ 2 = t ^ 4 := by rw [← ht2]; ring
  have hu_le_t4 : u ≤ t ^ 4 := by linarith only [hu_le_s2, hs2_t4]
  have ht2_le : t ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ ht_pos.le ht_le 2; norm_num at this; exact this
  have ht3_le : t ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ ht_pos.le ht_le 3; norm_num at this; exact this
  have ht4_le : t ^ 4 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ ht_pos.le ht_le 4; norm_num at this; exact this
  have ht6_le : t ^ 6 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ ht_pos.le ht_le 6; norm_num at this; exact this
  have hperA : 3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - (7 / 96) * t ^ 4 ≤ A.permanent := by
    have h1 := perm_H4_blockDiag1 Y
    rw [← A_eq_H4_blockDiag1 hA] at h1
    have hQ := Qmat_le_for_ball Y
    have hcub_sq := perm3_sq_le_frob Y
    have hcub : -(t ^ 3 / 18) ≤ (1 / 4) * Y.permanent := by
      have hsq1 : ((1 / 4) * Y.permanent) ^ 2 = (1 / 16) * Y.permanent ^ 2 := by ring
      have ht6 : (t ^ 3 / 18) ^ 2 = s ^ 3 / 324 := by rw [← ht2]; ring
      have hsq2 : ((1 / 4) * Y.permanent) ^ 2 ≤ (t ^ 3 / 18) ^ 2 := by
        change Y.permanent ^ 2 ≤ 4 / 81 * s ^ 3 at hcub_sq
        linarith only [hcub_sq, hsq1, ht6]
      have htn : 0 ≤ t ^ 3 / 18 := by positivity
      nlinarith only [hsq2, htn]
    rw [h1]
    change 3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - 7 / 96 * t ^ 4 ≤
      3 / 32 + 1 / 16 * s + 1 / 4 * Y.permanent + 1 / 32 * s ^ 2 + 1 / 16 * u - 3 / 8 * Qmat Y
    change Qmat Y ≤ 7 / 36 * s ^ 2 + 1 / 4 * u at hQ
    linarith only [hQ, hcub, hu_le_t4, ht2, hs2_t4]
  have hL_pos : 0 < 3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - (7 / 96) * t ^ 4 := by
    linarith only [sq_nonneg t, ht3_le, ht4_le]
  have hperAAT : (A * Aᵀ).permanent ≤ 3 / 32 + t ^ 4 / 16 + t ^ 6 / 18 + (3 / 32) * t ^ 8 := by
    have h1 := perm_H4_blockDiag1 Z
    rw [← AAT_eq_H4_blockDiag1 hA] at h1
    have hQZ_nn : 0 ≤ Qmat Z := by
      unfold Qmat Qrow Qcol
      exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
    have hperZ : (1 / 4) * Z.permanent ≤ t ^ 6 / 18 := by
      have hsq := perm3_sq_le_frob Z
      have hu3 : u ^ 3 ≤ (t ^ 4) ^ 3 := pow_le_pow_left₀ hu_nn hu_le_t4 3
      have hsq1 : ((1 / 4) * Z.permanent) ^ 2 = (1 / 16) * Z.permanent ^ 2 := by ring
      have ht12 : (t ^ 6 / 18) ^ 2 = (t ^ 4) ^ 3 / 324 := by ring
      have hsq2 : ((1 / 4) * Z.permanent) ^ 2 ≤ (t ^ 6 / 18) ^ 2 := by
        change Z.permanent ^ 2 ≤ 4 / 81 * u ^ 3 at hsq
        linarith only [hsq, hu3, hsq1, ht12]
      have htn : 0 ≤ t ^ 6 / 18 := by positivity
      nlinarith only [hsq2, htn]
    have hZ2_le : frobNormSq (Z * Zᵀ) ≤ u ^ 2 := by
      have hZT : Zᵀ = Z := by
        ext i j; simp [Z, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      rw [hZT]
      have hent : ∀ i j : Fin 3, ((Z * Z) i j) ^ 2 ≤
          (∑ k : Fin 3, (Z i k) ^ 2) * (∑ k : Fin 3, (Z k j) ^ 2) := fun i j => by
        rw [Matrix.mul_apply]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun k => Z i k) (fun k => Z k j)
      calc frobNormSq (Z * Z)
          = ∑ i : Fin 3, ∑ j : Fin 3, ((Z * Z) i j) ^ 2 := rfl
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, (Z i k) ^ 2) * (∑ k : Fin 3, (Z k j) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
        _ = (∑ i : Fin 3, ∑ k : Fin 3, (Z i k) ^ 2) * (∑ j : Fin 3, ∑ k : Fin 3, (Z k j) ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = u ^ 2 := by
            have hsw : (∑ j : Fin 3, ∑ k : Fin 3, (Z k j) ^ 2) = u := by
              rw [Finset.sum_comm]; rfl
            rw [hsw]; dsimp only [u, frobNormSq]; ring
    have hu2_le : u ^ 2 ≤ t ^ 8 := by
      calc u ^ 2 ≤ (t ^ 4) ^ 2 := pow_le_pow_left₀ hu_nn hu_le_t4 2
        _ = t ^ 8 := by ring
    rw [h1]
    change 3 / 32 + 1 / 16 * u + 1 / 4 * Z.permanent + 1 / 32 * u ^ 2 +
      1 / 16 * frobNormSq (Z * Zᵀ) - 3 / 8 * Qmat Z ≤ _
    linarith only [hQZ_nn, hperZ, hZ2_le, hu_le_t4, hu2_le]
  have hpoly : 32 * (3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - (7 / 96) * t ^ 4) ^ 2 -
      3 * (3 / 32 + t ^ 4 / 16 + t ^ 6 / 18 + (3 / 32) * t ^ 8) =
      t ^ 2 * (3 / 8 - t / 3 - t ^ 2 / 2 - (2 / 9) * t ^ 3 - (233 / 648) * t ^ 4 +
        (7 / 27) * t ^ 5 - (1 / 9) * t ^ 6) := by ring
  have hP_pos : 0 < 3 / 8 - t / 3 - t ^ 2 / 2 - (2 / 9) * t ^ 3 - (233 / 648) * t ^ 4 +
      (7 / 27) * t ^ 5 - (1 / 9) * t ^ 6 := by
    have ht5_nn : 0 ≤ t ^ 5 := by positivity
    linarith only [ht_le, ht2_le, ht3_le, ht4_le, ht5_nn, ht6_le]
  have hgap_pos : 0 < 32 * (3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - (7 / 96) * t ^ 4) ^ 2 -
      3 * (3 / 32 + t ^ 4 / 16 + t ^ 6 / 18 + (3 / 32) * t ^ 8) := by
    rw [hpoly]; positivity
  have hperA_sq : (3 / 32 + t ^ 2 / 16 - t ^ 3 / 18 - (7 / 96) * t ^ 4) ^ 2 ≤ A.permanent ^ 2 :=
    pow_le_pow_left₀ hL_pos.le hperA 2
  linarith only [hperA_sq, hperAAT, hgap_pos]

end -- noncomputable section
end Order4
end GyiresConjecture20
