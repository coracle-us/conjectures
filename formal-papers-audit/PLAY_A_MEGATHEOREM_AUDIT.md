# Play A Megatheorem Audit: Independent Verification of 15 `PaperLib` Targets (`formal-papers`)

## 1. Executive Summary

All **15/15** preregistered Play A targets from [`PREREGISTERED_COHORT.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/PREREGISTERED_COHORT.json) (`A1-1`–`A1-7` unchecked; `A2-1`–`A2-8` formula/table/high-blast) were audited by `@mega-oracle` ([REPORT.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/REPORT.md)), reviewed by `@lean-falsifier` ([PLAY_A_NULL_VERIFICATION.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/lean/PLAY_A_NULL_VERIFICATION.md)), and independently re-verified by `@referee`.

- **Overall Finding**: **0 bugs / 0 contradictions / 0 counterexamples** discovered across all 15 targets (**honest null result**).
- **Cohort Metadata Anomaly Confirmed**: `A1-1` ([MomentCurve.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean)) contains **0 `megatheorem` declarations** (line 14 `"pillar"` is inside a docstring; `search_paper_lib.py --module` reports `megatheorems: none`).
- **Independent Differential Test Re-Verification**: Re-executed both zero-float exact Python differential test suites ([test_fast_batch.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/test_fast_batch.py) and [test_remaining_batch.py](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/test_remaining_batch.py)); both exited with code `0` and `0` failures.
- **Independent Repo Hygiene & Static Verification (All 15/15 Files)**:
  - `rg -n "megatheorem |\bsorry\b|\baxiom\b|ofReduceBool|trustCompiler"` across all 15 target files confirmed exact `megatheorem` declaration line numbers for `A1-2`–`A1-7` and `A2-1`–`A2-8` and found **0** `sorry`, **0** raw `axiom`, **0** `ofReduceBool`, and **0** `trustCompiler` occurrences.
  - `check_source_options.py` exited `0` (`ALL_15_CHECK_SOURCE_OPTIONS_PASS`) on all 15/15 files.
  - `search_paper_lib.py --check-file` exited `0` (`0 FQN collisions`) on all 15/15 files, and `--check-l2` exited `0` on all 15/15 files (with one advisory `[L2:legacy_l2_redirect]` on `A1-2`).
- **Lean `v4.36.0` Kernel & `#print axioms` Verification (15 / 15 Targets)**: All **15 / 15** modules in `formal-papers` (`d081ab71d92aad862e8210b75907fd7dde874dd7`) passed independent Lean `v4.36.0` `lake build`, `lake exe axioms --module` (**1,051** audited declarations, **0** duplicates, **0** unexpected axioms), and `#print axioms` across all **15** expected megatheorem declarations (0 megatheorems in `A1-1` `MomentCurve.lean`, 15 across `A1-2`–`A2-8`, each depending strictly on `[propext, Classical.choice, Quot.sound]` and its own valid `@[megatheorem]` axiom), recorded in [`play_a_kernel_check.json`](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a_kernel_check.json).

---

## 2. Independent Verification Matrix (15 / 15 Targets)

| ID | Target File & `megatheorem` Line(s) | Exact Differential / Static Checks Re-Verified | Repo Hygiene (`check_source_options` / `--check-file` / `--check-l2` / `sorry`) | Verdict |
|---|---|---|---|---|
| `A1-1` | [MomentCurve.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean#L14) (*no `megatheorem`*) | Confirmed 0 `megatheorem` decls (`megatheorems: none`); L14 is a docstring | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean (No `megatheorem`)** |
| `A1-2` | [ExceptionalModuliPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/CarmichaelNumber/ExceptionalModuliPillar.lean#L759) (`Nat.alfordGranvillePomerance_primesMod`) | `test_remaining_batch.py`: `gluedQuadraticResidues` exact count `= φ(L')/2^ω(L')` | PASS / 0 FQN collisions / `legacy_l2_redirect` advisory / 0 `sorry` | **Clean** |
| `A1-3` | [GeneralizedRiemannHypothesis.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean#L272) (`re_eq_half_of_LFunction_eq_zero`) | Scoped to Dirichlet `L`-functions; `σ₀ = 1/2` equiv & `s = 0` trivial-zero sharpness audited | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A1-4` | [MullerPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/QuadraticForm/MeanSquare/MullerPillar.lean#L56) (`muller_gramReprCount_sq_sum_higher`) | `test_remaining_batch.py`: `Q=2·I₃` `r₃[1..5]=[6,12,8,6,24]`, mean-sq ratio `17489/600` | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A1-5` | [MilinovichNgPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/RiemannZeta/ZetaDerivativeMoments/MilinovichNgPillar.lean#L1236) (`milinovich_ng_off_diagonal_zero_moment`) | `test_remaining_batch.py`: coprime bijection, `nonPrincipalExpKernel (L=2..15)`, Gonek `P₂` algebra | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A1-6` | [AsymptoticPillars.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/SteinhausMultiplicative/AsymptoticPillars.lean#L154) (`harper_steinhaus_first_moment_bounds`) | `test_remaining_batch.py`: rational `exp(e) < 16` (`log log 16 > 1`) & elementary `J={1,2}` bounds | PASS / 0 FQN collisions / `existing_l2` / 0 `sorry` | **Clean** |
| `A1-7` | [GraphIsomorphismPillar.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Computability/Complexity/GraphIsomorphismPillar.lean#L73) (`babai_graphIso_quasiPolyTime`) | `test_remaining_batch.py`: `encodeFinSimpleGraph` injective on all 12 graphs `n=0..3` | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-1` | [OrderClassification.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/Classification/OrderClassification.lean#L62) (`finite_isSimpleGroup_and_natCard_eq_iff`) | `test_fast_batch.py`: all 26 ATLAS sporadic orders + Lie-type spot checks; `n=0,1` proved unconditionally | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-2` | [Matveev.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/DiophantineApproximation/Matveev.lean#L819) (`matveev_reducedDegree_linearForm_log`) | `test_remaining_batch.py`: rational `e/2 < 1.4`, `D_red = 3/2`, `B = 0` sharpness; `B=0` lemma audited in Lean | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-3` | [BurnessGuralnick.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/BurnessGuralnick.lean#L175) (`burnessGuralnick_primitive_primeOrder_fpr`) | `test_remaining_batch.py`: `M₁₁`, `AGL`, `PSL₂(8/16)`, `Sp₆(2)` (`4/7`, `5/14`), sharpness checks | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-4` | [BiluHanrotVoutier.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/NumberTheory/LehmerSequence/BiluHanrotVoutier.lean#L1155) (`biluHanrotVoutier_ge_five`) | `test_fast_batch.py`: `1 ≤ a < 160, -50 ≤ b < 400, 5 ≤ k ≤ 30, k≠6` exhaustive search (`0` mismatches) | PASS / 0 FQN collisions / `existing_l2` / 0 `sorry` | **Clean** |
| `A2-5` | [SymmetricPlanePartition.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SymmetricFunction/BoxPartition/SymmetricPlanePartition.lean#L353) (`koutschanKauersZeilberger_qTSPP`) | `test_fast_batch.py`: exact `ℤ[X]` identity verified for `n = 0..4` (`T₃(0..4)=1,2,5,16,66`) | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-6` | [GuralnickMaroti.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean#L51) (`guralnick_maroti_commutator_bound`) | `test_remaining_batch.py`: `D_{2m}`, Heisenberg mod `p`, extremal 2-groups, `A₄, S₄, A₅, S₅` | PASS / 0 FQN collisions / `existing_l2` / 0 `sorry` | **Clean** |
| `A2-7` | [AckermanCrossing.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/StructuralDecomposition/AckermanCrossing.lean#L182-L190) (`pach_radoicic_tardos_toth_linear_crossing_le`, `IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le`) | `test_remaining_batch.py`: `1/29 < 2000/57963`, `K_n`, `K_{m,n}`, `K₂`/`K₅` sharpness; `5|E|-139/6|V|≤cr` arithmetic verified in Lean | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |
| `A2-8` | [AgostonPalvolgyi.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/SimpleGraph/UnitDistance/AgostonPalvolgyi.lean#L680) (`four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi`) | `test_remaining_batch.py`: planar `u(1..14)`, Moser `(7,11)`, `Q_d`, Lenz `K_{30,30}` | PASS / 0 FQN collisions / `canonical_hub` / 0 `sorry` | **Clean** |

---

## 3. Re-Run Command Logs

1. **Differential suites (`test_fast_batch.py && test_remaining_batch.py`)** — exit code `0`:
   ```text
   [A2-1] All 26 sporadic orders match ATLAS decimal values exactly.
   [A2-1] Lie-type order formulas pass exact isomorphism spot checks.
   [A2-4] BHV search (1 <= a < 160, -50 <= b < 400, 5 <= k <= 30, k!=6): 0 mismatches.
   [A2-5] q-TSPP exact Z[X] identity verified for n=0 (deg=0, T_3(0)=1).
   [A2-5] q-TSPP exact Z[X] identity verified for n=1 (deg=1, T_3(1)=2).
   [A2-5] q-TSPP exact Z[X] identity verified for n=2 (deg=10, T_3(2)=5).
   [A2-5] q-TSPP exact Z[X] identity verified for n=3 (deg=40, T_3(3)=16).
   [A2-5] q-TSPP exact Z[X] identity verified for n=4 (deg=110, T_3(4)=66).
   [A2-2] Matveev constants, e/2 < 1.4, concrete linear forms, D_red=3/2, and B=0 sharpness verified.
   [A2-3] Burness-Guralnick M_11, AGL, PSL_2(2^f), Sp_6(2) (4/7 & 5/14), and sharpness checks verified.
   [A2-6] Guralnick-Maroti bound verified on D_{2m}, Heisenberg mod p, class-2 extremal 2-groups, A_4, S_4, A_5, S_5.
   [A2-7] AckermanCrossing 1/29, 2000/57963, K_n, K_{m,n}, and K_2/K_5 sharpness verified.
   [A2-8] AgostonPalvolgyi exact u(1..14), convex degree bound, Q_d, and Lenz K_{30,30} verified.
   [A1-2] gluedQuadraticResidues exact enumeration and phi(L')/2^omega(L') identity verified.
   [A1-4] 3D primitive even Gram form Q=2*I_3 verified: r3[1..5]=[6, 12, 8, 6, 24], mean-sq ratio=17489/600.
   [A1-5] Milinovich-Ng coprime bijection, nonPrincipalExpKernel (L=2..15), and Gonek algebra verified.
   [A1-6] Steinhaus elementary bounds and exp(e) < 16 (log log 16 > 1) verified.
   [A1-7] encodeFinSimpleGraph exact injectivity verified on all 12 graphs for n=0..3.
   ALL REMAINING EXACT DIFFERENTIAL TESTS PASSED (0 FAILURES).
   ```

2. **Repo hygiene & declaration verification (`check_source_options.py`, `search_paper_lib.py --check-file`, `--check-l2`, `rg`)** — all exited `0` across all 15/15 target files (`0 sorry`, `0 axiom`, `0 ofReduceBool`, `0 trustCompiler`, `0 FQN collisions`).
