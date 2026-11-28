import Conjectures.GyiresConjecture20.Defs
import Conjectures.GyiresConjecture20.Structural
import Conjectures.GyiresConjecture20.Order3
import Conjectures.GyiresConjecture20.UniformId
import Conjectures.GyiresConjecture20.GaussianMother
import Conjectures.GyiresConjecture20.SubmatrixPerm
import Conjectures.GyiresConjecture20.AllNNeighborhood
import Conjectures.GyiresConjecture20.Order4Analytic
import Conjectures.GyiresConjecture20.Order4Outer
import Conjectures.GyiresConjecture20.Order4TreeTop
import Conjectures.GyiresConjecture20.Order4Complete

/-!
# Gyires's Permanent Ratio Conjecture (Minc Conjecture 20): Complete Lean 4 Entrypoint

This umbrella module re-exports the complete machine-checked resolution of Gyires's
Permanent Ratio Conjecture (Minc Conjecture 20) and the stronger single-term permanent
inequality `d_n n * (A * Aᵀ).permanent ≤ A.permanent ^ 2`, compiled strictly with
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) using pure kernel
reduction throughout.

## Exported Headline Theorems (namespace `GyiresConjecture20`)

### Structural & General-Order Theorems (`Structural.lean`)
- `cauchyBinet_permanent`, `permanent_mul_transpose_eq_sum_sq`, `permanent_sos_identity`,
  `two_mul_permanent_sq_le`
- `d_n_add_lt_mul`
- `permanent_mul_sq_le`, `gyiresSingleTerm_iff_submultiplicative`,
  `gyiresConj20_of_singleTerm`, `gyiresConj20_strict_of_singleTerm`,
  `gyiresConj20_with_eq_of_singleTerm`,
  `d_n_mul_permanent_mul_transpose_eq_multinomial`,
  `vanDerWaerden_of_all_gyiresSingleTerm`, `blockDirectSum_gyiresSingleTerm_strict`
- `posSemidef_permanent_nonneg`, `posSemidef_permanent_add_ge`,
  `permanent_mul_transpose_le_of_perm_equiv_posSemidef`,
  `gyiresSingleTerm_of_perm_equiv_posSemidef_of_vdw`,
  `gyiresSingleTerm_strict_of_perm_equiv_posSemidef_of_vdw_strict`
- `gyires_single_term_order1`, `gyires_single_term_order2`, `gyires_conjecture20_order2`

### Complete Order `n = 3` Resolution (`Order3.lean`)
- `vanDerWaerden_order3`, `permanent_contraction_order3`
- `gyires_single_term_order3`, `gyires_conjecture20_order3`,
  `gyiresSingleTerm_of_perm_equiv_posSemidef_order3`

### Complete Order `n = 4` Resolution on All of `Ω_4` (`Order4Analytic.lean`, `Order4Outer.lean`, `Order4TreeTop.lean`, `Order4Complete.lean`)
- `Order4.order4_ball_strict`: exact analytic strict proof on `0 < ‖A - J_4‖_F^2 ≤ 1/4`
- `Order4.checkTree_sound` & `Order4.rootCertTree_ok`: pure-kernel verified Q20
  branch-and-bound certificate covering `‖A - J_4‖_F^2 ≥ 1/4`
- `order4_outer_strict`, `order4_single_term_strict`
- `gyires_single_term_order4`:
  `∀ A ∈ Ω_4, 3 * (A * Aᵀ).permanent ≤ 32 * A.permanent ^ 2 ∧ (equality ↔ A = J_mat 4)`
- `gyires_conjecture20_order4`:
  `∀ A ∈ Ω_4, 3 * ((A * Aᵀ).permanent + (Aᵀ * A).permanent + 2 * (A * A).permanent) ≤ 128 * A.permanent ^ 2 ∧ (equality ↔ A = J_mat 4)`

### All-`n` Families & Explicit Neighborhood Theorems (`UniformId.lean`, `GaussianMother.lean`, `SubmatrixPerm.lean`, `AllNNeighborhood.lean`)
- `robinHood_bargmann_fock`, `uniform_add_id_gyiresSingleTerm`, `uniform_add_id_gyiresConj20`
- `invMills_second_deriv_pos`, `truncated_gaussian_mother`
- `tail_bound_frob`, `tail_bound_frob_ge5`, `tail_bound_schatten1`
- `gyires_neighborhood_frob`, `gyires_neighborhood_frob_conj20`,
  `gyires_neighborhood_schatten1`, `gyires_neighborhood_lowRank`
-/
