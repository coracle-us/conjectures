# Play A Lean Falsifier — Honest Null Result & Sample Module Verification

- **Agent**: `lean-falsifier`
- **Oracle input**: `@mega-oracle` completed all 15/15 Play A targets (`A1-1`..`A1-7`, `A2-1`..`A2-8`) with **0 bugs / 0 contradictions / 0 counterexamples** ([REPORT.md](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/play_a/oracle/REPORT.md)).
- **Outcome**: No standalone `False` reproducer or discrepancy proof was triggered (honest null result).

## 1. Environment & Single-Module Checking Inspection

- **Toolchain pinned by `formal-papers`** ([lean-toolchain](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/lean-toolchain)): `leanprover/lean4:v4.36.0`
- **Local `elan toolchain list` output**:
  ```text
  leanprover/lean4:v4.15.0
  leanprover/lean4:v4.27.0
  leanprover/lean4:v4.33.1
  ```
- **Local `.lake` / sparse-checkout state**:
  - `formal-papers-audit/repos/formal-papers/.lake` does not exist.
  - Sparse checkout (`GIT_CONFIG_GLOBAL=/dev/null git -C formal-papers-audit/repos/formal-papers sparse-checkout list`) includes `PaperLib/Combinatorics`, `PaperLib/Computability`, `PaperLib/GroupTheory`, `PaperLib/LinearAlgebra`, `PaperLib/NumberTheory`, `PaperLib/RingTheory/HabiroRing`, `scripts` (does not include `PaperLib/Meta/` or `annotations/`).
  - Per brief (`use lake exe cache get ONLY if needed for a confirmed candidate; NEVER compile all of PaperLib`), `lake exe cache get` and `v4.36.0` toolchain download were **not** invoked because 0 bug candidates arose.
- **Single-module audit mechanism inspected**:
  - [lakefile.toml](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/lakefile.toml): defines `PaperLib` (`globs = ["PaperLib.*"]`), `warningAsError = true`, `warn.sorry = true`, and executables `runLinter`, `module-system`, `axioms`, `kernel-check`, `cache`.
  - [Axioms.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/scripts/Axioms.lean): `lake exe axioms --module <Mod>` audits a built module's transitive axioms against `[propext, Classical.choice, Quot.sound]` plus private `<thmName>.megatheoremAx` axioms owned by non-`Meta` `PaperLib.*` modules and kernel-matched to `@[megatheorem]` (and rejects `megatheorem` contagion without `@[megatheorem_corollary]`, raw axioms, and duplicate declarations).

## 2. Sample PaperLib Module Verification (Static / Repo-Tool Checks)

Sample module verified: [GuralnickMaroti.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean) (`A2-6`), plus `A1-1` anomaly check on [MomentCurve.lean](file:///Users/mcbee/Documents/GitHub/coracle/conjectures/formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean).

### Commands & Exact Stdout

1. **Source policy, declaration/megatheorem scan, FQN collision, and L2 taxonomy checks on `GuralnickMaroti.lean`**:
   ```bash
   python3 formal-papers-audit/repos/formal-papers/scripts/check_source_options.py formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean && echo "check_source_options: PASS" && python3 formal-papers-audit/repos/formal-papers/scripts/search_paper_lib.py --module PaperLib.GroupTheory.BoundedConjugacy.GuralnickMaroti && python3 formal-papers-audit/repos/formal-papers/scripts/search_paper_lib.py --check-file PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean && python3 formal-papers-audit/repos/formal-papers/scripts/search_paper_lib.py --check-l2 PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean
   ```
   Stdout (exit code `0`):
   ```text
   check_source_options: PASS
   === PaperLib.GroupTheory.BoundedConjugacy.GuralnickMaroti (PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean, 191L, 11 public decls) ===
     imports: PaperLib.GroupTheory.BoundedConjugacy.Basic, PaperLib.Meta.Megatheorem, Mathlib.GroupTheory.Commutator.Basic, Mathlib.GroupTheory.SpecificGroups.Dihedral, PaperLib.GroupTheory.BoundedConjugacy.Neumann, PaperLib.GroupTheory.Commutator.CommutingProbability
     megatheorems (1): Group.guralnick_maroti_commutator_bound (direct)
     namespaces: Group
     L51: megatheorem Group.guralnick_maroti_commutator_bound (G : Type u) [Group G] {n : ℕ} (hn : 1 < n) [Group.IsNBFC G n] : Finite ↥(_root_.commutator G) ∧ (Nat.card ↥(_root_.commutator G) : ℝ) < (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2)
     L60: theorem Group.guralnick_maroti_natCard_commutator_lt (G : Type u) [Group G] {n : ℕ} (hn : 1 < n) [Group.IsNBFC G n] : (Nat.card ↥(_root_.commutator G) : ℝ) < (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2)
     L69: theorem Group.bfcNumber_guralnick_maroti_lt (G : Type u) [Group G] [Group.IsBFC G] (hn : 1 < Group.bfcNumber G) : (Nat.card ↥(_root_.commutator G) : ℝ) < (Group.bfcNumber G : ℝ) ^ ((7 + Real.logb 2 (Group.bfcNumber G : ℝ)) / 2)
     L78: theorem Group.bfcNumber_guralnick_maroti_lt_of_not_isMulCommutative (G : Type u) [Group G] [Group.IsBFC G] (hnc : ¬ IsMulCommutative G) : (Nat.card ↥(_root_.commutator G) : ℝ) < (Group.bfcNumber G : ℝ) ^ ((7 + Real.logb 2 (Group.bfcNumber G : ℝ)) / 2)
     L103: theorem Group.neumann_vaughanLee_commutator_bound (G : Type u) [Group G] (n : ℕ) [Group.IsNBFC G n] : Finite ↥(_root_.commutator G) ∧ (Nat.card ↥(_root_.commutator G) : ℝ) ≤ (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2)
     L121: theorem Group.neumann_vaughanLee_natCard_commutator_le (G : Type u) [Group G] (n : ℕ) [Group.IsNBFC G n] : (Nat.card ↥(_root_.commutator G) : ℝ) ≤ (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2)
     L130: theorem Group.bfcNumber_neumann_vaughanLee_le (G : Type u) [Group G] [Group.IsBFC G] : (Nat.card ↥(_root_.commutator G) : ℝ) ≤ (Group.bfcNumber G : ℝ) ^ ((3 + 5 * Real.logb 2 (Group.bfcNumber G : ℝ)) / 2)
     L140: theorem Group.guralnick_maroti_base_two (G : Type u) [Group G] [Group.IsNBFC G 2] : Finite ↥(_root_.commutator G) ∧ (Nat.card ↥(_root_.commutator G) : ℝ) < ((2 : ℕ) : ℝ) ^ ((7 + Real.logb 2 ((2 : ℕ) : ℝ)) / 2)
     L155: theorem Group.guralnick_maroti_base_two_witness : ¬ IsMulCommutative (DihedralGroup 4) ∧ Group.IsNBFC (DihedralGroup 4) 2 ∧ Nat.card ↥(_root_.commutator (DihedralGroup 4)) = 2 ∧ (Nat.card ↥(_root_.commutator (DihedralGroup 4)) : ℝ) < ((2 : ℕ) : ℝ) ^ ((7 + R…
     L171: theorem Group.guralnick_maroti_sharpness_at_one (G : Type u) [Group G] [Group.IsNBFC G 1] : Nat.card ↥(_root_.commutator G) = 1 ∧ ((1 : ℕ) : ℝ) ^ ((7 + Real.logb 2 (1 : ℕ)) / 2) = 1
     L181: theorem Group.guralnick_maroti_sharpness_at_one_witness : Nontrivial (Multiplicative (ZMod 3)) ∧ Group.IsNBFC (Multiplicative (ZMod 3)) 1 ∧ Nat.card ↥(_root_.commutator (Multiplicative (ZMod 3))) = 1 ∧ ((1 : ℕ) : ℝ) ^ ((7 + Real.logb 2 (1 : ℕ)) / 2) = 1
   OK: PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean (11 public decl(s) checked via live-scan, 0 FQN collisions across Mathlib,TauCeti,Cslib,CslibFrontier,PaperLib).
   OK (existing_l2, 3 existing file(s)): PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean
   ```

2. **`A1-1` (`MomentCurve.lean`) `megatheorem: none` confirmation & checks**:
   ```bash
   python3 formal-papers-audit/repos/formal-papers/scripts/search_paper_lib.py --module PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.MomentCurve
   ```
   Stdout (exit code `0`):
   ```text
   === PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.MomentCurve (PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean, 1243L, 15 public decls) ===
     imports: PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.BilleraLeeShelling
     megatheorems: none
     namespaces: PaperLib.CombPolytope
   ...
   ```
   Also `check_source_options.py`, `--check-file`, and `--check-l2` all exited `0` (`0 FQN collisions`, `OK (canonical_hub)`).

3. **Zero `sorry` / raw `axiom` / `ofReduceBool` / `trustCompiler` scan on both files**:
   ```bash
   rg -n "\bsorry\b|\baxiom\b|ofReduceBool|trustCompiler" formal-papers-audit/repos/formal-papers/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean formal-papers-audit/repos/formal-papers/PaperLib/Combinatorics/Polytope/ContainersGTheoremCore/MomentCurve.lean
   ```
   Exit code `1` (0 matches).

## 3. Scope Limitation Note

Lean kernel compilation (`lake build` / `lake exe axioms --module`) under `leanprover/lean4:v4.36.0` was **not** run because `v4.36.0` is not installed in `~/.elan/toolchains`, `.lake` caches are absent, `PaperLib/Meta` is outside the sparse checkout, and `lake exe cache get` was withheld per the confirmed-candidate-only rule.
