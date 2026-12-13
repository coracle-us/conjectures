# Sharp rank thresholds and positivity in Lean

This is a standalone project using Lean 4.33.1 and Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`. No import of another project's local theorems is required. The mathematical guide is [here](../../README.md).

## Replay

In a copy of this directory with no `.lake` folder, link the corresponding prebuilt package cache, or provide an equivalent pinned Mathlib cache. Set `PACKAGES` to the absolute path of the populated dependency directory, matching the [manifest](lake-manifest.json). The checker expects conventional Git checkouts with version 2 or 3 indexes.

```sh
mkdir -p .lake
ln -s "${PACKAGES:?Set PACKAGES to the full path of the dependency cache}" .lake/packages
python3 -B check.py
python3 -B check.py --fresh-source
```

The second command with Python copies just the sources and configuration into a temporary project for a fresh build with the same dependencies. This isolates local compiled files. The script checks dependency revisions and tracked bytes against the pinned git worktrees, scans the project sources, runs Lake, inspects constants including private and generated ones, checks the union of their axioms and replays the local modules via Lean's checker. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Some constants use fewer. This uses the pinned dependencies and Lean installation as the trust base.

## Results and scope

* `Pencils.lean` gives `vandermonde_below_threshold`. It includes the empty sum at rank zero, positive weights, distinct phase tuples and linear independence. `Threshold.lean` supplies the general PSD Toeplitz theorem.
* `Pencils/Exact.lean` proves both sharp thresholds, including existence of first failures. `RangeTest.lean` and `Endpoint.lean` treat range, support, extremality and the Hankel index. Definitions of the finite rank tests appear in the sources.
* `Pencils/Separation.lean` gives strict separation on the torus with **fixed** support for analytic factors. `Positivstellensatz.lean` proves strict positivity on nonzero binary pairs and failure of `IsSumSq` in the full real polynomial ring. `Weight.lean` and `Unrestricted.lean` justify passing from arbitrary polynomial squares to the specified multidegree. The separating Hankel rank is sharp.
* The classification by active coordinates, the detailed triple normal form and the explicit rational lower estimate for the exhibited polynomial in the manuscript are mathematical proofs outside this formal statement. Existence of strict separation in the formal proof uses compactness.

See `AUDIT.log` and `CLEAN.log` for the original and fresh checks, and `REPLAY.log` for the verification of the transferred source package. Each successful log covers 91 modules, 931 constants and 760 theorem constants. 555 constants use all three permitted axioms.
