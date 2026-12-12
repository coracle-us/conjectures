/-
Copyright 2026 Jon McBee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Conjectures.MincProblem8.Order4Complete

/-!
# Minc Problem 8 at Order `n = 4`: Main Exported Theorems

This module provides the top-level exported theorems resolving Minc's Problem 8
(monotonicity of `f_A(θ) = per((1 - θ) J_4 + θ A)` for `θ ∈ [0, 1]`) completely on the
order-`4` Birkhoff polytope `Ω_4`:

- `minc_problem8_order4_deriv_nonneg`: `0 ≤ mincP8Deriv A θ` for all `A ∈ Ω_4`, `θ ∈ [0, 1]`
- `minc_problem8_order4_monotone`: `MonotoneOn (mincP8Poly A) (Set.Icc 0 1)` for all `A ∈ Ω_4`
- `minc_problem8_order4_strictMono_iff`: `StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) ↔ A ≠ J_mat 4`
- `minc_problem8_order4_equality_locus`: `mincP8Deriv A 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A`
- Plus re-exports of `Order4Complete` (`order4_bernA2_nonneg_iff`, `mincP8_order4_endpoint`,
  `mincP8_order4_strict_increasing`, `mincP8_order4_deriv_gap`) and `fourCycle_ordered_pairs_card`.

Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`,
`admit`, `axiom`, `native_decide`, `unsafe`, or `implemented_by`.
-/

open scoped Matrix BigOperators
open Matrix

namespace MincProblem8

open GyiresConjecture20

/-- Derivative nonnegativity for Minc's Problem 8 on `Ω_4`:
for every `4 × 4` doubly stochastic matrix `A` and every `θ ∈ [0, 1]`,
`0 ≤ mincP8Deriv A θ`. -/
theorem minc_problem8_order4_deriv_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ mincP8Deriv A θ := by
  rw [← deriv_mincP8Poly A θ]
  exact (mincP8_order4_strict_increasing hA).1 θ hθ

/-- Strict interior derivative positivity for Minc's Problem 8 on `Ω_4 \ {J_4}`:
whenever `A ∈ Ω_4` and `A ≠ J_mat 4`, `0 < mincP8Deriv A θ` for all `θ ∈ (0, 1)`. -/
theorem minc_problem8_order4_deriv_pos {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) (hne : A ≠ J_mat 4) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < mincP8Deriv A θ := by
  rw [← deriv_mincP8Poly A θ]
  exact (mincP8_order4_strict_increasing hA).2.2.1 hne θ hθ

/-- Monotonicity of `f_A(θ) = per((1 - θ) J_4 + θ A)` on `[0, 1]` for all `A ∈ Ω_4`. -/
theorem minc_problem8_order4_monotone {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    MonotoneOn (mincP8Poly A) (Set.Icc (0 : ℝ) 1) :=
  (mincP8_order4_strict_increasing hA).2.1

/-- Strict monotonicity dichotomy on `Ω_4`:
`f_A` is strictly increasing on `[0, 1]` if and only if `A ≠ J_4`. -/
theorem minc_problem8_order4_strictMono_iff {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    StrictMonoOn (mincP8Poly A) (Set.Icc (0 : ℝ) 1) ↔ A ≠ J_mat 4 :=
  (mincP8_order4_strict_increasing hA).2.2.2.1

/-- Exact right-endpoint stationarity locus at `θ = 1` on `Ω_4`:
`f'_A(1) = 0` if and only if `A = J_4` or `A = (P + Q) / 2` for one of the `72` unordered
`4`-cycle pairs `{P, Q} ⊂ S_4`. -/
theorem minc_problem8_order4_equality_locus {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsDoublyStochastic A) :
    mincP8Deriv A 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A := by
  rw [← deriv_mincP8Poly A 1]
  exact (mincP8_order4_strict_increasing hA).2.2.2.2

end MincProblem8

namespace Conjectures.MincProblem8

export _root_.MincProblem8 (
  IsDoublyStochastic
  J_mat
  d_n
  frobNormSq
  mincP8Poly
  mincP8Deriv
  hasDerivAt_mincP8Poly
  sigma2
  sigma3
  bernA0
  bernA1
  bernA2
  IsFourCycle
  IsFourCycleMidpoint
  fourCycle_ordered_pairs_card
  order4_outer_certified
  order4_bernA2_nonneg_iff
  mincP8_order4_endpoint
  mincP8_order4_strict_increasing
  mincP8_order4_deriv_gap
  minc_problem8_order4_deriv_nonneg
  minc_problem8_order4_deriv_pos
  minc_problem8_order4_monotone
  minc_problem8_order4_strictMono_iff
  minc_problem8_order4_equality_locus
)

end Conjectures.MincProblem8
