# One ideal, one state

This Lean 4.33.1 project proves the single-ideal construction, the sparse
witness and the exact white-noise thresholds in *Which partial separability
classes exist?* It imports the definitions of `BlockProduct`, `pure` and
`profile` from the parent partition-classes package.

## Statements

The module `WBLabels.lean` collects the main results in
`PartitionClasses.Labels`. The site type may be any nonempty finite type.
An ideal is a nonempty lower set of setoids. `Proper H` excludes the
one-block partition. `Fits H q` means that each maximal partition in H
has at most q blocks. `Tight H q` also requires equality for at least one
of them. These hypotheses imply q ≥ 2.

* `atom_theorem` gives a positive semidefinite zero-one matrix X with
  trace N equal to the number of words whose equality partition is
  outside H. It lies in the individual product cone of every partition
  outside H. The state X/N passes precisely the ideals L with L ⊈ H.
* `witness_theorem` gives the diagonal projector F onto qh distinct
  words, where h is the number of maximal partitions in H. It proves
  Hermiticity of W = (q−1)C + F − |u⟩⟨u|, the exact complex trace
  pairings tr(WX) = −q and tr(W) = q(q−2+h), and nonnegativity on
  the full mixed cone. This gives the lower bound for every fitting q.
* `sharp_theorem` proves the equivalence for X + εI at a tight q, with
  threshold 1/(q−2+h). It also proves the trace-one version for all
  white fractions p in [0,1]. The threshold is
  qⁿ/(qⁿ + N(q−2+h)), including equality and both endpoints.

## Proof map

`ProductCones` and `TraceSection` identify the trace-one slice of the
unnormalized product cone with the original convex hull. `ColorWords`,
`PhaseRule`, `PhaseAction` and `Coherence` construct Y by iterated four-phase
averaging on pairs of sites. This gives the same entries as the
cube-root averaging in the paper. `Atom` and `AtomPositive` give X and
the positive profile implication.

`KoberBase`, `KoberPair` and `Kober` prove the scalar inequality by compact
minimization and a two-coordinate product-preserving perturbation. The
boundary uses Cauchy–Schwarz. `MaximalColors`, `Sparse`, `Witness`,
`OrbitProduct` and `WitnessCone` prove the orbit counts, product identity
and separation. `RepairCounts` and `Repair` build the tight decomposition
and bound its diagonal remainder. `Threshold` and `WhiteNoise` finish the
two equivalences.

## Replay

Keep the parent package one directory above this directory. The pin is
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. With its dependencies
available, use Python 3.11 or later and run

```sh
LEAN_NUM_THREADS=1 python3 -B check.py
```

The checker hashes this package and the parent inputs, builds all 21
local modules, inspects every local declaration including generated and
private names, and invokes `leanchecker` on every module. It requires
the exact axiom union `propext`, `Classical.choice`, `Quot.sound`. The
recorded inventory in `AUDIT.log` includes 265 declarations, of which
208 are theorem declarations. The parent has a separate checker and
audit log.
