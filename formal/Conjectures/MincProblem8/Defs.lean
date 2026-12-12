import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Order4Analytic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Minc Problem 8 at Order `n = 4`: Core Definitions & Derivative Formula

This module defines:
- `mincP8Poly A θ = ((1 - θ) • J_4 + θ • A).permanent`,
- `mincP8Deriv A θ` and the unconditional proof `hasDerivAt_mincP8Poly` that
  `HasDerivAt (mincP8Poly A) (mincP8Deriv A θ) θ` for every `4 × 4` real matrix `A` and `θ : ℝ`,
- `sigma2 A`, `sigma3 A` (sums of `2 × 2` and `3 × 3` subpermanents),
- The degree-`2` Bernstein coefficients `bernA0 A`, `bernA1 A`, `bernA2 A` of `mincP8Deriv A θ / θ`,
- Shared Walsh–Hadamard scalar definitions (`walshY`, `walshZ`, `walshS`, `walshD`, `walshK`, `walshU`),
- `Box4` for the integer interval outer checker,
- `permMat`, `IsFourCycle`, and `IsFourCycleMidpoint` classifying the `72` unordered `4`-cycle
  equality pairs in `S_4`.
-/

open scoped Matrix BigOperators
open Matrix Finset

namespace MincProblem8

export GyiresConjecture20 (IsDoublyStochastic J_mat d_n frobNormSq)

/-! ## Core Polynomial, Subpermanents, and Derivative -/

/-- The Minc Problem 8 interpolation polynomial at order `n = 4`:
`f_A(θ) = per((1 - θ) J_4 + θ A)`. -/
noncomputable def mincP8Poly (A : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) : ℝ :=
  (((1 - θ) • J_mat 4 + θ • A)).permanent

/-- Explicit derivative `f'_A(θ)` of `mincP8Poly A` at `θ`. -/
noncomputable def mincP8Deriv (A : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
    (A (σ k) k - J_mat 4 (σ k) k) *
      ∏ i ∈ Finset.univ.erase k, ((1 - θ) • J_mat 4 + θ • A) (σ i) i

/-- Sum of permanents of all `2 × 2` submatrices of `A : Matrix (Fin 4) (Fin 4) ℝ`. -/
noncomputable def sigma2 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ r0 : Fin 4, ∑ r1 : Fin 4, if r0 < r1 then
    ∑ c0 : Fin 4, ∑ c1 : Fin 4, if c0 < c1 then
      A r0 c0 * A r1 c1 + A r0 c1 * A r1 c0
    else 0
  else 0

/-- Sum of permanents of all `3 × 3` submatrices of `A : Matrix (Fin 4) (Fin 4) ℝ`. -/
noncomputable def sigma3 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ r : Fin 4, ∑ c : Fin 4, (A.submatrix (Fin.succAbove r) (Fin.succAbove c)).permanent

/-- First Bernstein coefficient `A_0(A) = (σ_2(A) - 9/2) / 4`. -/
noncomputable def bernA0 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (sigma2 A - 9 / 2) / 4

/-- Middle Bernstein coefficient `A_1(A) = (3 σ_3(A) - σ_2(A)) / 8`. -/
noncomputable def bernA1 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (3 * sigma3 A - sigma2 A) / 8

/-- Endpoint Bernstein coefficient `A_2(A) = 4 per(A) - σ_3(A) / 4 = f'_A(1)`. -/
noncomputable def bernA2 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  4 * A.permanent - sigma3 A / 4

private lemma hasDerivAt_entry (A : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) (r c : Fin 4) :
    HasDerivAt (fun t : ℝ => ((1 - t) • J_mat 4 + t • A) r c)
      (A r c - J_mat 4 r c) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) * J_mat 4 r c) (-J_mat 4 r c) θ := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (1 : ℝ)
    simpa using hsub.mul_const (J_mat 4 r c)
  have h2 : HasDerivAt (fun t : ℝ => t * A r c) (A r c) θ := by
    simpa using (hasDerivAt_id θ).mul_const (A r c)
  have hsum := h1.add h2
  have hfn : (fun t : ℝ => ((1 - t) • J_mat 4 + t • A) r c) =
      ((fun t : ℝ => (1 - t) * J_mat 4 r c) + fun t : ℝ => t * A r c) := by
    ext t; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfn]
  simpa [sub_eq_add_neg, add_comm] using hsum

private lemma hasDerivAt_perm_term (A : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4)) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => ∏ i : Fin 4, ((1 - t) • J_mat 4 + t • A) (σ i) i)
      (∑ k : Fin 4, (A (σ k) k - J_mat 4 (σ k) k) *
        ∏ i ∈ Finset.univ.erase k, ((1 - θ) • J_mat 4 + θ • A) (σ i) i) θ := by
  have h := HasDerivAt.finsetProd (u := Finset.univ)
    (fun i _ => hasDerivAt_entry A θ (σ i) i)
  have hfn : (fun t : ℝ => ∏ i : Fin 4, ((1 - t) • J_mat 4 + t • A) (σ i) i) =
      ∏ i : Fin 4, fun t : ℝ => ((1 - t) • J_mat 4 + t • A) (σ i) i := by
    ext t; simp [Finset.prod_apply]
  rw [hfn]
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]

/-- Unconditional derivative theorem: `HasDerivAt (mincP8Poly A) (mincP8Deriv A θ) θ`
for every `4 × 4` real matrix `A` and every `θ : ℝ`. -/
theorem hasDerivAt_mincP8Poly (A : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) :
    HasDerivAt (mincP8Poly A) (mincP8Deriv A θ) θ := by
  unfold mincP8Poly mincP8Deriv Matrix.permanent
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hasDerivAt_perm_term A σ θ)
  exact h

/-- `deriv (mincP8Poly A) θ = mincP8Deriv A θ`. -/
lemma deriv_mincP8Poly (A : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) :
    deriv (mincP8Poly A) θ = mincP8Deriv A θ :=
  (hasDerivAt_mincP8Poly A θ).deriv

/-- `mincP8Poly A` is differentiable everywhere on `ℝ`. -/
lemma differentiable_mincP8Poly (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Differentiable ℝ (mincP8Poly A) :=
  fun θ => (hasDerivAt_mincP8Poly A θ).differentiableAt

/-- At `θ = 0`, `mincP8Poly A 0 = 3 / 32`. -/
lemma mincP8Poly_zero (A : Matrix (Fin 4) (Fin 4) ℝ) :
    mincP8Poly A 0 = 3 / 32 := by
  unfold mincP8Poly
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rw [GyiresConjecture20.J_mat_permanent, GyiresConjecture20.d_n_four]

/-- At `θ = 1`, `mincP8Poly A 1 = A.permanent`. -/
lemma mincP8Poly_one (A : Matrix (Fin 4) (Fin 4) ℝ) :
    mincP8Poly A 1 = A.permanent := by
  unfold mincP8Poly
  simp

private lemma fin4_sum_erase_prod (f : Fin 4 → ℝ) (g : Fin 4 → ℝ) :
    ∑ k : Fin 4, f k * ∏ i ∈ Finset.univ.erase k, g i =
      f 0 * (g 1 * g 2 * g 3) + f 1 * (g 0 * g 2 * g 3) +
      f 2 * (g 0 * g 1 * g 3) + f 3 * (g 0 * g 1 * g 2) := by
  have h0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have h1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have h2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma perm4_prod_erase_eq_sigma3 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
      sigma3 A := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (∑ k : Fin 4, ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
      (A (σ 1) 1 * A (σ 2) 2 * A (σ 3) 3) +
      (A (σ 0) 0 * A (σ 2) 2 * A (σ 3) 3) +
      (A (σ 0) 0 * A (σ 1) 1 * A (σ 3) 3) +
      (A (σ 0) 0 * A (σ 1) 1 * A (σ 2) 2) := fun σ => by
    simpa using fin4_sum_erase_prod (fun _ => (1 : ℝ)) (fun i => A (σ i) i)
  simp_rw [hterm]
  rw [← Fintype.sum_equiv GyiresConjecture20.Order4.perm4Equiv _ _ (fun _ => rfl)]
  rw [GyiresConjecture20.Order4.fin24_sum]
  have hLHS :
      (∑ k ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} :
          Finset (Fin 24)), 0) = 0 := by simp
  have hL :
      (A (GyiresConjecture20.Order4.perm4Equiv 0 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 0 2) 2 * A (GyiresConjecture20.Order4.perm4Equiv 0 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 0 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 0 2) 2 * A (GyiresConjecture20.Order4.perm4Equiv 0 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 0 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 0 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 0 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 0 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 0 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 0 2) 2) +
      (A (GyiresConjecture20.Order4.perm4Equiv 1 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 1 2) 2 * A (GyiresConjecture20.Order4.perm4Equiv 1 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 1 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 1 2) 2 * A (GyiresConjecture20.Order4.perm4Equiv 1 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 1 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 1 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 1 3) 3 +
       A (GyiresConjecture20.Order4.perm4Equiv 1 0) 0 * A (GyiresConjecture20.Order4.perm4Equiv 1 1) 1 * A (GyiresConjecture20.Order4.perm4Equiv 1 2) 2) =
      (A 1 1 * A 2 2 * A 3 3 + A 0 0 * A 2 2 * A 3 3 + A 0 0 * A 1 1 * A 3 3 + A 0 0 * A 1 1 * A 2 2) +
      (A 1 1 * A 3 2 * A 2 3 + A 0 0 * A 3 2 * A 2 3 + A 0 0 * A 1 1 * A 2 3 + A 0 0 * A 1 1 * A 3 2) := rfl
  clear hLHS hL
  unfold sigma3
  simp only [Fin.sum_univ_four, GyiresConjecture20.Order4.permanent_fin3, Matrix.submatrix_apply]
  change
    (A 1 1 * A 2 2 * A 3 3 + A 0 0 * A 2 2 * A 3 3 + A 0 0 * A 1 1 * A 3 3 + A 0 0 * A 1 1 * A 2 2) +
    (A 1 1 * A 3 2 * A 2 3 + A 0 0 * A 3 2 * A 2 3 + A 0 0 * A 1 1 * A 2 3 + A 0 0 * A 1 1 * A 3 2) +
    (A 2 1 * A 1 2 * A 3 3 + A 0 0 * A 1 2 * A 3 3 + A 0 0 * A 2 1 * A 3 3 + A 0 0 * A 2 1 * A 1 2) +
    (A 2 1 * A 3 2 * A 1 3 + A 0 0 * A 3 2 * A 1 3 + A 0 0 * A 2 1 * A 1 3 + A 0 0 * A 2 1 * A 3 2) +
    (A 3 1 * A 1 2 * A 2 3 + A 0 0 * A 1 2 * A 2 3 + A 0 0 * A 3 1 * A 2 3 + A 0 0 * A 3 1 * A 1 2) +
    (A 3 1 * A 2 2 * A 1 3 + A 0 0 * A 2 2 * A 1 3 + A 0 0 * A 3 1 * A 1 3 + A 0 0 * A 3 1 * A 2 2) +
    (A 0 1 * A 2 2 * A 3 3 + A 1 0 * A 2 2 * A 3 3 + A 1 0 * A 0 1 * A 3 3 + A 1 0 * A 0 1 * A 2 2) +
    (A 0 1 * A 3 2 * A 2 3 + A 1 0 * A 3 2 * A 2 3 + A 1 0 * A 0 1 * A 2 3 + A 1 0 * A 0 1 * A 3 2) +
    (A 2 1 * A 0 2 * A 3 3 + A 1 0 * A 0 2 * A 3 3 + A 1 0 * A 2 1 * A 3 3 + A 1 0 * A 2 1 * A 0 2) +
    (A 2 1 * A 3 2 * A 0 3 + A 1 0 * A 3 2 * A 0 3 + A 1 0 * A 2 1 * A 0 3 + A 1 0 * A 2 1 * A 3 2) +
    (A 3 1 * A 0 2 * A 2 3 + A 1 0 * A 0 2 * A 2 3 + A 1 0 * A 3 1 * A 2 3 + A 1 0 * A 3 1 * A 0 2) +
    (A 3 1 * A 2 2 * A 0 3 + A 1 0 * A 2 2 * A 0 3 + A 1 0 * A 3 1 * A 0 3 + A 1 0 * A 3 1 * A 2 2) +
    (A 0 1 * A 1 2 * A 3 3 + A 2 0 * A 1 2 * A 3 3 + A 2 0 * A 0 1 * A 3 3 + A 2 0 * A 0 1 * A 1 2) +
    (A 0 1 * A 3 2 * A 1 3 + A 2 0 * A 3 2 * A 1 3 + A 2 0 * A 0 1 * A 1 3 + A 2 0 * A 0 1 * A 3 2) +
    (A 1 1 * A 0 2 * A 3 3 + A 2 0 * A 0 2 * A 3 3 + A 2 0 * A 1 1 * A 3 3 + A 2 0 * A 1 1 * A 0 2) +
    (A 1 1 * A 3 2 * A 0 3 + A 2 0 * A 3 2 * A 0 3 + A 2 0 * A 1 1 * A 0 3 + A 2 0 * A 1 1 * A 3 2) +
    (A 3 1 * A 0 2 * A 1 3 + A 2 0 * A 0 2 * A 1 3 + A 2 0 * A 3 1 * A 1 3 + A 2 0 * A 3 1 * A 0 2) +
    (A 3 1 * A 1 2 * A 0 3 + A 2 0 * A 1 2 * A 0 3 + A 2 0 * A 3 1 * A 0 3 + A 2 0 * A 3 1 * A 1 2) +
    (A 0 1 * A 1 2 * A 2 3 + A 3 0 * A 1 2 * A 2 3 + A 3 0 * A 0 1 * A 2 3 + A 3 0 * A 0 1 * A 1 2) +
    (A 0 1 * A 2 2 * A 1 3 + A 3 0 * A 2 2 * A 1 3 + A 3 0 * A 0 1 * A 1 3 + A 3 0 * A 0 1 * A 2 2) +
    (A 1 1 * A 0 2 * A 2 3 + A 3 0 * A 0 2 * A 2 3 + A 3 0 * A 1 1 * A 2 3 + A 3 0 * A 1 1 * A 0 2) +
    (A 1 1 * A 2 2 * A 0 3 + A 3 0 * A 2 2 * A 0 3 + A 3 0 * A 1 1 * A 0 3 + A 3 0 * A 1 1 * A 2 2) +
    (A 2 1 * A 0 2 * A 1 3 + A 3 0 * A 0 2 * A 1 3 + A 3 0 * A 2 1 * A 1 3 + A 3 0 * A 2 1 * A 0 2) +
    (A 2 1 * A 1 2 * A 0 3 + A 3 0 * A 1 2 * A 0 3 + A 3 0 * A 2 1 * A 0 3 + A 3 0 * A 2 1 * A 1 2) =
    _
  have hR :
      (Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧ Fin.succAbove (0 : Fin 4) 2 = 3 ∧
       Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧ Fin.succAbove (1 : Fin 4) 2 = 3 ∧
       Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
       Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧ Fin.succAbove (3 : Fin 4) 2 = 2) := by
    decide
  rcases hR with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

/-- At `θ = 1`, `mincP8Deriv A 1 = bernA2 A = 4 * A.permanent - sigma3 A / 4`. -/
lemma mincP8Deriv_at_one (A : Matrix (Fin 4) (Fin 4) ℝ) :
    mincP8Deriv A 1 = bernA2 A := by
  unfold mincP8Deriv bernA2
  have h1 : ∀ σ : Equiv.Perm (Fin 4), ∀ k : Fin 4,
      ((A (σ k) k - J_mat 4 (σ k) k) *
        ∏ i ∈ Finset.univ.erase k, ((1 - (1 : ℝ)) • J_mat 4 + (1 : ℝ) • A) (σ i) i) =
      A (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i -
      (1 / 4 : ℝ) * ∏ i ∈ Finset.univ.erase k, A (σ i) i := by
    intro σ k
    have hJ : J_mat 4 (σ k) k = (1 / 4 : ℝ) := by simp [J_mat]
    have hmat : ((1 - (1 : ℝ)) • J_mat 4 + (1 : ℝ) • A) = A := by simp
    rw [hJ, hmat, sub_mul]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hperm : (∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
      A (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) = 4 * A.permanent := by
    have hterm : ∀ σ : Equiv.Perm (Fin 4),
        (∑ k : Fin 4, A (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
        4 * ∏ i : Fin 4, A (σ i) i := fun σ => by
      rw [fin4_sum_erase_prod, Fin.prod_univ_four]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  rw [hperm, perm4_prod_erase_eq_sigma3]
  ring

/-! ## Shared Walsh–Hadamard Scalars & Outer Interval Box -/

/-- The `3 × 3` Walsh–Hadamard block `Y` of `A : Matrix (Fin 4) (Fin 4) ℝ`. -/
noncomputable def walshY (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  GyiresConjecture20.Order4.walshBlock A

/-- The `3 × 3` Gram matrix `Z = Y * Yᵀ`. -/
noncomputable def walshZ (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  walshY A * (walshY A)ᵀ

/-- Total Frobenius energy `s = ‖Y‖_F^2 = ‖A - J_4‖_F^2`. -/
noncomputable def walshS (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  frobNormSq (walshY A)

/-- Diagonal Gram sum `D = Z₀₀^2 + Z₁₁^2 + Z₂₂^2`. -/
noncomputable def walshD (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (walshZ A 0 0) ^ 2 + (walshZ A 1 1) ^ 2 + (walshZ A 2 2) ^ 2

/-- Off-diagonal Gram energy `K = 2 (Z₀₁^2 + Z₀₂^2 + Z₁₂^2) = u - D`. -/
noncomputable def walshK (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2 * ((walshZ A 0 1) ^ 2 + (walshZ A 0 2) ^ 2 + (walshZ A 1 2) ^ 2)

/-- Squared Frobenius norm of `Z`, `u = ‖Y Yᵀ‖_F^2 = D + K`. -/
noncomputable def walshU (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  frobNormSq (walshZ A)

/-- Integer interval box in `(a, b, c, K)` for the outer certificate tree. -/
structure Box4 where
  aLo : Int
  aHi : Int
  bLo : Int
  bHi : Int
  cLo : Int
  cHi : Int
  kLo : Int
  kHi : Int
  deriving Repr, DecidableEq

/-! ## Permutation Matrices & The 4-Cycle Equality Locus -/

/-- `0/1` permutation matrix `(P)_{ij} = [P i = j]` in `Matrix (Fin 4) (Fin 4) ℝ`. -/
def permMat (P : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if P i = j then 1 else 0

/-- Predicate asserting that `σ ∈ S_4` is a single `4`-cycle. -/
def IsFourCycle (σ : Equiv.Perm (Fin 4)) : Prop :=
  σ.IsCycle ∧ σ.support.card = 4

/-- Predicate asserting that `A = (P + Q) / 2` for `P, Q ∈ S_4` with `P⁻¹ * Q` a `4`-cycle. -/
def IsFourCycleMidpoint (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ P Q : Equiv.Perm (Fin 4), IsFourCycle (P⁻¹ * Q) ∧ A = (1 / 2 : ℝ) • (permMat P + permMat Q)

/-- Standard `4`-cycle `(0 1 2 3)` in `Equiv.Perm (Fin 4)`. -/
def stdFourCycle : Equiv.Perm (Fin 4) where
  toFun i := match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  invFun i := match i with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `4`-cycle midpoint `A_0 = (I_4 + C_4) / 2`. -/
noncomputable def stdFourCycleMidpoint : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (permMat 1 + permMat stdFourCycle)

end MincProblem8
