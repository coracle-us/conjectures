import Conjectures.MincProblem14.Defs
import Conjectures.MincProblem14.AllNStationary
import Conjectures.MincProblem14.AllNBoundaryKKT
import Conjectures.MincProblem14.AllNHessian
import Conjectures.MincProblem14.AllNAFReduction
import Conjectures.MincProblem14.Order6Certs

/-!
# Minc Problem 14 on Brualdi's Cohesive Matrix Family `C_n = J_n - I_n + E_{11}`: Entrypoint

This module collects the stationary point, local estimates and boundary results
on Brualdi's cohesive matrix family `C_n = J_n - I_n + E_{11}` for `n ≥ 4`, compiled
strictly with standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`),
zero `sorry`, and zero `native_decide`.
Import `Conjectures.MincProblem14.BirkhoffSublevels` for the complete release,
including `SingleSphereFull` and the reduction to the two quantitative estimates.

## Exported Headline Theorems (namespace `MincProblem14`)

### Core Definitions & Brualdi Face (`Defs.lean`)
- `derangement`, `derangement_succ_mul`, `derangement_le_half_factorial`
- `IsInBrualdiFace`, `IsInZeroDiagFace`, `brualdiLine`, `brualdiLine_isInBrualdiFace`
- `tStar`, `aStar`, `bStar`, `XStar`, `XStar_isInBrualdiFace`
- `TangentBrualdi`, `hessianQuad`

### Theorem 1 — Exact `S_{n-1}`-Invariant Stationary Point for All `n ≥ 4` (`AllNStationary.lean`)
- `brualdiLine_permanent`: exact polynomial permanent on `brualdiLine n t`
- `hasDerivAt_brualdiLine_permanent`, `brualdiLine_permanent_strictAntiOn`,
  `brualdiLine_permanent_strictMonoOn`, `XStar_permanent_lt_zeroDiag`:
  `per(X*(n)) < per(X(0)) = d_n / (n - 1)^n`
- `cofactor_XStar_active_eq`: exact active KKT cofactor equality `c_{ij} = per(X*(n))`
- `cofactor_XStar_diag_lt`: strict interior margin `c_{ii} < per(X*(n))` for `i ≥ 1`

### Theorem 2 — All-`n` Boundary Elimination & London KKT Variance Identity (`AllNBoundaryKKT.lean`)
- `derangement_div_pow_lt_factorial`, `decomp_min_lower_bound`:
  `d_n / (n - 1)^n < (n - 1)! / (n - 1)^(n - 1)`
- `min_x00_pos_of_conj44`: conditional elimination of the `x_{11} = 0` face `Ω(J_n - I_n)`
  from VdW + Conjecture 44 (explicit hypotheses, zero custom axioms)
- `min_not_partlyDecomposable_of_vdw`: elimination of all partly decomposable matrices in `Ω(C_n)`
  from VdW (explicit hypothesis)
- `london_kkt_of_minimizer`: self-contained London KKT theorem (`cofactor X* i j ≥ per(X*)` on support,
  `=` when `X* i j > 0`) proved via the permanent variance identity

### Theorem 3 — Full 5-Irrep Spectral Gap & Strict Local Minimality for All `n ≥ 4` (`AllNHessian.lean`)
- `hessianQuad_XStar_lower_bound`: uniform all-`n` spectral gap
  `∃ λ > 0, ∀ V ∈ TangentBrualdi n, λ * ‖V‖_F^2 ≤ hessianQuad (X*(n)) V`
- `hessianQuad_XStar_pos`: strict positive definiteness on `TangentBrualdi n \ {0}`
- `XStar_strict_local_min`: `X*(n)` is a strict local minimizer of `permanent` on `Ω(C_n)` for all `n ≥ 4`

### Theorem 4 — Boundary Saddle & Alexandrov–Fenchel / Lorentzian Reduction (`AllNAFReduction.lean`)
- `boundarySaddleN4_permanent`, `boundarySaddleN4_kkt_all_support`, `boundarySaddleN4_gt_XStar`,
  `boundarySaddleAvgN4_permanent_and_fails_kkt`: explicit `n = 4` boundary KKT saddle `Y = 1/2(P_1 + P_2)`
- `af_diagonal_cofactor_le`: AF diagonal cofactor bound
- `n4_zero12_forces_b3b4_zero`: structural zero-entry elimination at `n = 4`

### Exact `C_6` / `C_7` Symmetric Certificates & Certified `C_6` Local Ball (`Order6Certs.lean`)
- `per_XStar_6`, `per_XStar_7`
- `c6_f2_s4z2_gt_XStar6`, `c6_f2_s4_gt_XStar6`, `c7_f2_s5_gt_XStar7`
- `tangentBrualdi_eq_basis_sum`, `T_perm_one_XStar6_eq_zero`, `hessian_XStar_6_lower_bound`
- `T3_bound`, `XStar_6_strict_local_min_ball`
-/
