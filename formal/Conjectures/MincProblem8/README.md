# `Conjectures.MincProblem8` — Lean 4.33.1 Formalization of Minc's Problem 8 at Order 4

Complete **Lean 4.33.1 + Mathlib kernel-verified formalization** of Minc's Problem 8 on the order-4 Birkhoff polytope $\Omega_4$ via Walsh–Hadamard conjugation, analytic local neighborhoods, and a 96-shard Q20 pure-kernel interval branch-and-bound certificate.

Companion preprint (v1.0, Birkhoff-polytope flags proof): **Preprint 19**, *Permanent monotonicity in order four via flags of the Birkhoff polytope* ([`doi:10.5281/zenodo.25108864`](https://doi.org/10.5281/zenodo.25108864), [`../../preprints/19-minc-problem-8-monotonicity-order-4/`](../../preprints/19-minc-problem-8-monotonicity-order-4/)).

## Main Formalized Theorems (`Main.lean`)

All headline results are exported from [`Main.lean`](Main.lean) under both `MincProblem8` and `Conjectures.MincProblem8`, for every $4 \times 4$ doubly stochastic matrix `A : Matrix (Fin 4) (Fin 4) ℝ` (`IsDoublyStochastic A`):

- **`minc_problem8_order4_deriv_nonneg`**: `0 ≤ mincP8Deriv A θ` for all `θ ∈ Set.Icc 0 1`.
- **`minc_problem8_order4_deriv_pos`**: `A ≠ J_mat 4 → θ ∈ Set.Ioo 0 1 → 0 < mincP8Deriv A θ`.
- **`minc_problem8_order4_monotone`**: `MonotoneOn (mincP8Poly A) (Set.Icc 0 1)`.
- **`minc_problem8_order4_strictMono_iff`**: `StrictMonoOn (mincP8Poly A) (Set.Icc 0 1) ↔ A ≠ J_mat 4`.
- **`minc_problem8_order4_equality_locus`**: `mincP8Deriv A 1 = 0 ↔ A = J_mat 4 ∨ IsFourCycleMidpoint A` (the $J_4$ barycenter plus the `72` unordered $4$-cycle pairs `{P, Q} ⊂ S_4` certified by `fourCycle_ordered_pairs_card`).
- Re-exported `Order4Complete` theorems: `order4_bernA2_nonneg_iff`, `mincP8_order4_endpoint`, `mincP8_order4_strict_increasing`, `mincP8_order4_deriv_gap`, and `order4_outer_certified`.

## Proof Architecture & Axiom Hygiene

1. **Bernstein–Walsh–Hadamard Reduction (`Defs.lean`, `WalshBernstein.lean`, `FlagReduction.lean`, `Quantitative.lean`):**
   - `hasDerivAt_mincP8Poly` and `mincP8Deriv_eq_bernstein` express $f_A'(\theta) = \theta\bigl((1-\theta)^2 A_0(A) + 2\theta(1-\theta) A_1(A) + \theta^2 A_2(A)\bigr)$, with $A_0(A) = s/8 \ge 0$ and `bernA1_ge` proving $A_1(A) \ge (s^2 + s)/16 + K/8 \ge 0$ globally on $\Omega_4$.
   - `WalshBernstein.lean` establishes the exact $Q_{\mathrm{orth}}$ SOS identity (`Qorth_sos_identity`), the sharp 4-simplex row envelope `qStar`, and the cubic excess minorant $m_3(r) = r^2 + g_3(r)$ (`bernA2_ge_row_m3`, `bernA2_ge_H3`).
2. **Analytic Local Neighborhoods (`LocalNeighborhoods.lean`):**
   - **Lemma L5 (`j4_ball_bernA2_pos`):** Strict positivity $A_2(A) > 0$ on the $J_4$-ball $0 < s \le 1/5$.
   - **Lemmas L6–L7 (`fourCycle_ordered_pairs_card`, `fourCycle_taylor_pos`, `fourCycle_ball_bernA2_pos`, `fourCycle_ball_deriv_pos`):** Exact enumeration of all `72` unordered $4$-cycle pairs (`p.1 < p.2` with `P⁻¹ Q` a 4-cycle), exact Taylor proof on `fcZSum ≤ 1/88 ∧ |fcDelta| ≤ 1/5`, and $S_4 \times S_4$ bridge from the $\varepsilon = 1/4000$ spectral 4-cycle ball `in4CycleBallReal A`.
3. **Analytic Helper Bounds (`WalshBounds.lean`):**
   - Formalizes the 5 algebraic/spectral helper families used by the outer checker: `L_cs` (`bernA2_ge_L_cs` + `f38`), `L_x` (`Qrow_add_half_Qcol_le`), sharper `2x B1` / `B2_coupled` / `B3_coupled` minorants (`bernA2_ge_two_B1`, `bernA2_ge_B2_coupled`, `bernA2_ge_B3_coupled`), Weyl column bounds & 10-pair `qStar` simplex maximum (`weyl_col_bounds`, `exists_two_breakpoints_qStar_ge`), and `S4` dual + Rayleigh column-row coupling (`walshS4_ge_dual`, `rayleigh_col_ge`, `three_half_walshS4_ge_rayleigh_dual`).
4. **Pure-Kernel Q20 Outer Certificate (`Order4Outer.lean`, `Order4Tree1..96.lean`, `Order4TreeTop.lean`, `Order4Complete.lean`):**
   - `Order4Outer.lean` formalizes outward-rounded Q20 interval arithmetic and tree soundness (`26,332` leaves across `52,370` tree nodes and `693,586` column-simplex cells, `0` uncertified).
   - `Order4Tree1.lean`..`Order4Tree96.lean` + `Order4TreeTop.lean` verify all `96` balanced shards purely inside Lean's kernel via `decide` (`order4_outer_certified`).
   - `Order4Complete.lean` combines the $J_4$-ball, $4$-cycle ball, and outer certificate into `order4_bernA2_nonneg_iff`, `mincP8_order4_endpoint`, `mincP8_order4_strict_increasing`, and `mincP8_order4_deriv_gap`.

Every theorem across all `106` modules (`115,018` lines) builds with **zero** `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `partial`, `CSimp`, or `skipKernelTC`, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Breakdown

| Module(s) | Files | Lines | Role / Key Results |
|:---|---:|---:|:---|
| [`Defs.lean`](Defs.lean) | 1 | 298 | `mincP8Poly`, `mincP8Deriv`, `hasDerivAt_mincP8Poly`, Bernstein & Walsh scalars, `Box4`, `IsFourCycleMidpoint` |
| [`WalshBernstein.lean`](WalshBernstein.lean) | 1 | 1,266 | Lemmas L1–L4 (`mincP8Deriv_eq_bernstein`, `bernA1_ge`, `Qorth_sos_identity`, `bernA2_ge_row_m3`, `bernA2_ge_H3`) |
| [`LocalNeighborhoods.lean`](LocalNeighborhoods.lean) | 1 | 2,921 | Lemmas L5–L7 (`j4_ball_bernA2_pos`, `fourCycle_ordered_pairs_card`, `fourCycle_taylor_pos`, `fourCycle_ball_bernA2_pos`) |
| [`WalshBounds.lean`](WalshBounds.lean) | 1 | 1,145 | `bernA2_ge_L_cs`, `Qrow_add_half_Qcol_le`, `bernA2_ge_two_B1`/`B2_coupled`/`B3_coupled`, `weyl_col_bounds`, `exists_two_breakpoints_qStar_ge`, `three_half_walshS4_ge_rayleigh_dual` |
| [`FlagReduction.lean`](FlagReduction.lean) | 1 | 264 | Radial Bernstein/flag reduction (`flag_order4_of_endpoint`) |
| [`Quantitative.lean`](Quantitative.lean) | 1 | 210 | Quantitative derivative gap (`flag_deriv_bound_of_endpoint`) |
| [`Order4Outer.lean`](Order4Outer.lean) | 1 | 8,877 | Q20 interval checker & branch-and-bound soundness |
| `Order4Tree1..96.lean` | 96 | 97,243 | 96 balanced pure-kernel `decide` shards (`52,370` nodes, `26,332` leaves, `693,586` colCells) |
| [`Order4TreeTop.lean`](Order4TreeTop.lean) | 1 | 2,489 | Shard aggregator (`order4_outer_certified`) |
| [`Order4Complete.lean`](Order4Complete.lean) | 1 | 202 | `order4_bernA2_nonneg_iff`, `mincP8_order4_endpoint`, `mincP8_order4_strict_increasing`, `mincP8_order4_deriv_gap` |
| [`Main.lean`](Main.lean) | 1 | 103 | Headline exports (`minc_problem8_order4_*`) under `MincProblem8` & `Conjectures.MincProblem8` |
| **Total (`Conjectures.MincProblem8`)** | **106** | **115,018** | **All headline exports strictly on `[propext, Classical.choice, Quot.sound]`** |

## Related Research & Verification Artifacts

Design documents, standalone zero-floating-point Python 3 / `__int128` C++ verifiers, Q20 shard generator, and an order-5 Bernstein scan reside in [`../../lefttosolve/work/factory/state/permanent_sprint/p8_order4/`](../../lefttosolve/work/factory/state/permanent_sprint/p8_order4/):

- `PROOF_P8_N4.md` — Informal proof & module blueprint.
- `verify_p8_n4.py` — Standalone zero-dependency Python 3 symbolic + exact rational verifier and C++ certifier harness (all 5 checks pass).
- `certify_p8_4d_exact.cpp` — Standalone pure `__int128` Q30 4D branch-and-bound certifier (`2,075,800` certified leaves, `0` uncertified).
- `emit_lean_p8_shards.cpp` — Q20 adaptive certifier & 96-shard Lean emitter (`--self-check` `1170/1170` PASS).
- `diag_n5_fast.c` — Order-5 Bernstein diagnostic scan (`4,610,807` matrices in `8.00s`, all $b_0, b_1, b_2, b_3 \ge 0$).

## Reproducibility

```sh
# Build and kernel-verify the full formalization (from repository root)
cd formal && lake build Conjectures.MincProblem8.Main
```
