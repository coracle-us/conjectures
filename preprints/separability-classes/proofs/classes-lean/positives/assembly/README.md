# Assembling arbitrary labels

This Lean project proves the dimension condition in *Which partial
separability classes exist?* It imports the single-ideal atom construction
and the original partition-classes definitions from the two parent
directories.

The statements in `WBAssembly.lean` use the namespace
`PartitionClasses.Labels`. For an arbitrary nonempty upper set U of
nonempty ideals, `countFalse U` counts the maximal false ideals and
`palette U` is the maximum block count among their maximal partitions.

* `assembly_theorem` realizes U in any positive dimensions if every
  test is true. Otherwise it proves 2 ≤ q ≤ n, attainment of q by a
  maximal partition, and existence in every collection of dimensions
  d satisfying ∏ᵢ ⌊dᵢ/q⌋ ≥ r.
* `balanced` gives the equal local dimension q m whenever mⁿ ≥ r and
  r > 0. `finite_realization` gives existence in some equal finite
  dimensions for every label.
* `LocalBlocks` and `Coordinates` verify that local compression and
  extension by zero preserve the original product cones. `Slots`
  constructs disjoint local flags by integer division and proves
  `assemble_mixed`, the equivalence between the test on the assembled
  operator and the separate tests on every inserted block. `FalseIdeals`
  proves the order and counting statements. `Realization` inserts the
  atoms and normalizes the sum by its actual trace.

## Replay

Keep this directory inside `positives` beneath the parent partition
classes package. Use Python 3.11 or later, Lean 4.33.1 and the pinned
Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run

```sh
LEAN_NUM_THREADS=1 python3 -B check.py
```

The checker hashes local and prerequisite inputs, builds the modules,
checks the axiom dependencies of all 80 local declarations including
61 theorem declarations, then invokes `leanchecker` on all six modules.
`AUDIT.log` records the exact axiom union `propext`,
`Classical.choice`, `Quot.sound` and the successful replay. The two
prerequisite packages have their own checkers.
