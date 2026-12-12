# Which partial separability classes exist?

Jon McBee · Independent Researcher, Coracle · [ORCID](https://orcid.org/0009-0000-7524-4470) · December 12, 2026

Unrefereed preprint. OpenAI Codex contributed substantially to the mathematical exploration, proof development, Lean formalization, computational checks and writing.

## Claim and scope

[Szalay](https://arxiv.org/abs/1503.06071) asks whether all labels in the partial separability hierarchy occur. The paper takes the full family of nonempty partition ideals as the tests and separates two dimension regimes.

- On seventeen qubits, one label would require at least 25,708,104,786 distinct maximal partitions in an ensemble. The rank bound permits at most 17,179,869,184 terms. This refutes universal nonemptiness in fixed dimensions. Seventeen is the first violation for the uniform block-count test. Smaller counterexamples of other types remain possible.
- With growing local dimensions, the construction realizes all labels. Deterministic local operations and classical communication (LOCC) realize the inclusion order on a family of chosen representatives. Converting every source state between nonempty classes remains open here. The fixed-dimension obstruction to universal conversion uses an empty target.

The special two-color threshold follows from the fixed-partition criterion of [Dür and Cirac](https://arxiv.org/abs/quant-ph/9911044) by projection and convexification. [Han and Kye](https://arxiv.org/abs/1812.01227) previously realized all twenty three-party labels on three qubits. The paper cites a separate companion draft on the broader color-symmetric section for context. No result from that draft is needed for the arguments here.

## Read and reproduce

The self-contained [LaTeX manuscript](paper/main.tex) uses the AMS article class. Run pdfLaTeX twice from the paper directory to resolve references. The supplied review PDF was compiled with Tectonic.

From the package root, use Python 3.11 or later with its standard library.

```sh
python3 -B proofs/check_evidence.py
python3 -B proofs/verify/classes.py --bound 17 7 2
```

The first command compares source hashes and replay inventories with the five recorded audit logs and repeats the finite computations. These include the rank test, the width of the four-party ideal poset and an example with critical white fraction 9/44. The second prints the obstruction counts directly. The saved [finite results](proofs/examples/results.json) correspond to the default run of `classes.py`. The Python check verifies consistency of the supplied evidence. A fresh kernel replay requires the separate steps below.

## Formal coverage and fresh replay

Use Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and the pinned dependencies. Keep all five projects nested. With Elan, Lake and the toolchain installed, run from the package root. Obtaining missing dependencies and their build caches requires network access. The cache step can be omitted when dependencies are provisioned locally.

```sh
set -e
cd proofs/classes-lean
for project in . positives positives/assembly positives/assembly/interior positives/assembly/interior/joint
do
  (
    cd "$project"
    lake exe cache get
    LEAN_NUM_THREADS=1 REPLAY_JOBS=1 python3 -B check.py
  )
done
```

| Project | Mathematical scope |
|---|---|
| [Partition classes](proofs/classes-lean/README.md) | Rank bound, counting argument, empty label and its universal conversion consequence |
| [Single ideal](proofs/classes-lean/positives/README.md) | Explicit construction, witness and noise thresholds |
| [Assembly](proofs/classes-lean/positives/assembly/README.md) | Dimension criterion and realization with growing local dimensions |
| [Interior](proofs/classes-lean/positives/assembly/interior/README.md) | Rational positive definite centers and open neighborhoods |
| [Joint construction](proofs/classes-lean/positives/assembly/interior/joint/README.md) | Common representatives, explicit finite protocols and conversion order |

Each local checker builds its modules, inventories declarations, verifies the axiom union and invokes Lean's kernel checker. The five archived logs report 69 modules with the union `propext`, `Classical.choice`, `Quot.sound`. They document earlier runs. Packaging repeated the finite checks and the comparison with 89 distinct audited inputs. The dimension asymptotics, full interpretation in the LOCC literature and auxiliary invariant encoding rely on the written arguments.
