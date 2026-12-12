# A common family with a union law

This Lean project proves the simultaneous representative and conversion
result in *Which partial separability classes exist?* Its definitions of
partitions, product vectors and physical profiles are the ones used by
the other projects in this hierarchy.

## Main statement

In `WBJoint.lean`, `PartitionClasses.Labels.Joint.joint_theorem` takes
an arbitrary finite site type of cardinality n ≥ 2. If K is the number
of nonempty partition ideals, it produces a common family in equal
local dimensions

```text
n ⌈(K−1)^(1/n)⌉.
```

`joint_balanced` also permits any equal flag side m with mⁿ ≥ K−1.
`full_assignment` permits other local dimensions divisible by a
common palette size q ≥ n whenever there are at least K−1 joint flags.

The fields of `Joint.Family` in `Conversion.lean` certify all of the
following for the same A and Φ.

* For every label U the state A(U) has real rational entries, is
  positive definite, and lies in the relative interior of the class
  with exact profile U in the trace-one Hermitian affine space.
* Each Φ(V) is a unital, trace-preserving, completely positive complex
  linear map with an explicit finite local protocol.
* Φ(V)(A(U)) = A(U ∪ V) and Φ(V) ∘ Φ(W) = Φ(V ∪ W). The second
  equality is equality of linear maps on the full matrix space.
* A deterministic finite local protocol sends A(U) to A(V) if and
  only if U ⊆ V. The same equivalence holds if the target need only
  belong to the closure of the set of outputs of trace-preserving
  maps with a finite product Kraus representation.

## Protocol model

`FiniteLOCC` in `Adaptive.lean` is an inductively defined class of
finite-round protocols on the given local spaces. A round applies
one complete local instrument per site and broadcasts the outcome
tuple. The next protocol can depend on the full tuple. The identity
terminates a branch. `TensorOps`, `LocalLinear`, `ProductOperators` and
`Adaptive` prove trace preservation, the product Kraus representation,
and monotonicity of profiles. `CompletePositivity` checks the amplification
on arbitrary finite ancillary spaces directly. The closure result uses
compactness of each physical test. These statements require no
classification of infinite-round LOCC protocols.

`FlagMeasurement`, `Readout`, `ResetLocal`, `ResetData` and `Conditional`
give the actual instruments. The first round measures coordinate
flags. On selected tuples the second round uses the local matrix
units scaled by 1/√q and preserves the flag. Forgetting the second
outcomes replaces the data by the maximally mixed state times the
trace of that block. Unselected data is unchanged after measurement.

## States and strict margins

`AllIdeals` counts the proper ideals and proves the dimension bounds.
`JointChannels` and `JointStates` insert normalized atoms or white
blocks with the same total weight on each assigned tuple and prove
the union law. Unused tuples start with zero mass. `JointFraction`
and `JointInside` verify the common white fraction

```text
1 / [2 (1 + (K−1) nⁿ (n−2 + number of partitions))].
```

Each false ideal has a strict negative reading on its own tuple.
Every true test gains a positive identity term. The open-ball lemma
from the parent package then yields interior membership.
`JointRational` checks the real rational entries directly.

## Replay

Keep the directory hierarchy under `positives/assembly/interior`.
With Python 3.11 or later, Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
LEAN_NUM_THREADS=1 python3 -B check.py
```

The checker inventories all local and prerequisite sources by SHA256,
builds all 18 modules, checks the axiom dependencies of all 256 local
declarations including 191 theorem declarations, and runs `leanchecker`
on every local module. `AUDIT.log` records the standard axiom union
`propext`, `Classical.choice`, `Quot.sound`. The prerequisite projects
have their own checkers and logs.
