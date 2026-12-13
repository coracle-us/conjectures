# The four-phase body in Lean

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

## Proof map

| Result | Formal statement |
| --- | --- |
| Projection onto four entries on each axis | [CutFour.conjecture_one](CutFour/Basis.lean) and [CutFour.lift_iff](CutFour/Witness.lean) |
| Sum of squares at the minimum | [CutFour.minimum_sos and CutFour.nonnegative_iff_sos](CutFour/Sos.lean) |
| Membership, including zero minors | [CutTorus.membership](CutFour/Test.lean) |
| At most four terms | [CutTorus.four_iff](CutFour/Four.lean) |
| Weak sign straddling at rank three | [CutTorus.rank_three_test](CutFour/Signs.lean) |
| Three terms and the connected case | [CutTorus.length_three_iff and CutTorus.length_three_connected](CutFour/Three.lean) |
| Rank-four extreme lift and a second lift | [CutExample.rank_four_extreme and CutExample.different_lifts](CutFour/Example.lean) |
| Obstruction to preserving rank | [CutFlat.no_rank_preserving](CutFour/Flat.lean) |

In the formal sum of squares result the objective is real linear. An added constant cancels when subtracting the minimum. The alternating cubic uses the reverse overall sign from the paper. Squaring it, testing for a zero or requiring weak sign straddling gives the same answer in either convention. The classification of exposed faces meeting the positive definite cone and uniqueness on those faces are written arguments.

The full project includes auxiliary results on other bounds so the original replay inventory can be checked without change. [AUDIT.log](AUDIT.log), [CLEAN.log](CLEAN.log) and [REPLAY.log](REPLAY.log) each record 154 modules, 1,477 declarations and 1,185 theorem declarations, including 1,034 using all three permitted axioms. Mathlib and the other dependencies are referenced by revision and are obtained separately under their own licenses.
