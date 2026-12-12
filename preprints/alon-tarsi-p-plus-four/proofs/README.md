# Five odd orders of the extended Alon–Tarsi conjecture

Verification companion for the unrefereed preprint. The recorded Lean replay concerns the main result. The archive excludes build products and downloaded Mathlib dependencies.

| Order | Prime | Signed count modulo the prime squared |
|---:|---:|---:|
| 51 | 47 | 940 |
| 57 | 53 | 2332 |
| 65 | 61 | 732 |
| 77 | 73 | 3723 |
| 93 | 89 | 1780 |

The count is the sum of row signs times column signs over Latin squares with a zero diagonal and the first row in order. The formal proof includes equality with the fixed-diagonal difference divided by \((n-1)!\), expressed as an integer multiplication equality. Each residue implies nonvanishing and exact valuation one. The full extended conjecture and classical even-order conjecture remain outside the result.

## Hand to reviewers

1. [Original mathematical problem and scope](review/Original.md)
2. [Proof-free Lean 4 definitions and statements, Mathlib only](review/Blind.lean)
3. [Instructions for independent evaluation](review/Read-first.md)
4. [Ten-page research draft](../manuscript.pdf), to share after the blind phase

The Lean statement sheet is byte-identical to [the one used by the proof](lean/Blind.lean). The actual theorems [reviewed_orders, reviewed_residues, normalization](lean/PlusFour/Review.lean) have those definitions as their types. `Blind.FullConjecture` is a proposition only. No theorem asserts the universal statement.

## Clean formal verification

Start from a fresh copy of `lean/` with [Elan](https://github.com/leanprover/elan) available. The first command provisions pinned dependencies and Mathlib build products. With those present the proof needs no network, Python, C++ or external oracle.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build PlusFour
lake env lean Check.lean
lake env leanchecker -v --fresh PlusFour
```

The recorded run used a fresh project build directory with only the existing pinned `.lake/packages` dependency cache linked in. It rebuilt the imported Latin-square libraries and all new proof modules. The result was `Build completed successfully (9020 jobs).` on Lean 4.34.0, Mathlib 4.34.0. An Apple Silicon run took 7m40s. The imported library has nonfatal linter and deprecation warnings. No warning comes from the new proof files.

- [Clean build transcript](evidence/build.log)
- [Definitions, theorem types and 23 axiom checks](evidence/axioms.log)
- [Successful replay](evidence/replay.log) with `lake env leanchecker -v --fresh PlusFour` in 20m14s
- [Transcript audit, source scan and upstream comparison](evidence/audit.txt)

All checked theorems use only `propext`, `Classical.choice` and `Quot.sound`. The project uses no proof holes, extra axioms or `native_decide`. The arithmetic is checked in the Lean kernel. Cited results inside the formal dependency chain are supplied as source. The other mathematical contributions in the draft have the explicit scope below.

## How the proof fits together

| Part | Entry points under `lean/PlusFour/` |
|---|---|
| Congruence for odd orders, derivative at the fixed label | [Marker](lean/PlusFour/Marker.lean), [Bridge](lean/PlusFour/Bridge.lean) |
| One fixed permutation, free signs, partitions | [Frozen](lean/PlusFour/Frozen.lean), [Match](lean/PlusFour/Match.lean), [Pairs](lean/PlusFour/Pairs.lean), [Rows](lean/PlusFour/Rows.lean) |
| Seven odd slots per side and exact covers | [Alphabet](lean/PlusFour/Alphabet.lean), [Cover](lean/PlusFour/Cover.lean), DAG0–4, [Grid](lean/PlusFour/Grid.lean) |
| Ordinary factorial contraction, formal differential equations | [Gaussian](lean/PlusFour/Gaussian.lean), [Seed](lean/PlusFour/Seed.lean), [Wick](lean/PlusFour/Wick.lean), WickBatch0–4 |
| 145-term numerator and integer triangle | [Numerator](lean/PlusFour/Numerator.lean), [Recurrence](lean/PlusFour/Recurrence.lean), [Table](lean/PlusFour/Table.lean), TableData |
| Exact evaluation for every order, then eight numeric witnesses | [Eval](lean/PlusFour/Eval.lean), [Exact](lean/PlusFour/Exact.lean) |
| Prime criterion and five applications | [Result](lean/PlusFour/Result.lean), [Review](lean/PlusFour/Review.lean) |

`PlusFour.odd_digit` is a multiplied congruence for odd \(n=p+k+1\) and \(k\ge2\). `PlusFour.B_computable` identifies the four-slot auxiliary integer with the triangular algorithm for every order. `PlusFour.plus_four_criterion` combines the two for every prime \(p\ge5\). Pages 7–9 of the draft give further ordinary mathematical arguments, including the fast Euler-series formula and an integral D-finite series for even offsets. These refinements and the large computational study are outside the kernel proof of the five cases.

## Reproduce the arithmetic

From this folder with Python 3.9 or later, with assertions enabled, run

```sh
python3 -B experiments/check.py
python3 -B experiments/regenerate.py
python3 -B experiments/audit.py
python3 -B experiments/digits.py 89
```

[check.py](experiments/check.py) rebuilds the row terms and the numerator, verifies two polynomial identities after clearing denominators, evaluates the same integers three ways through 100, enumerates the defining count directly through order 6 and checks the known counts at 9, 11 and 15. The three methods share the mathematical reduction. [regenerate.py](experiments/regenerate.py) writes into a temporary folder and compares all 15 generated Lean files byte for byte. See [numeric checks](evidence/check.txt) and [reconstruction](evidence/regenerate.txt).

For the wider screen, use a fresh output directory. This is an integer-only, single-threaded calculation. The C++ program takes about ten minutes on the test machine. The verifier checks coverage and selected values, including all the zeros, with a separate Python evaluation.

```sh
out=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra experiments/screen.cpp -o "$out/screen"
"$out/screen" 1048576 > "$out/screen.csv"
cmp "$out/screen.csv" evidence/screen.csv
python3 -B experiments/verify_screen.py
```

The [raw results](evidence/screen.csv) and [cross-checks](evidence/verify-screen.txt) give nonzero digits for 82,020 of 82,023 primes \(5\le p<2^{20}\). The three zeros occur at 7, 317 and 795103. For a row `p,n,digit` the test returns \(AT(n)/p\bmod p\). A zero means this test is inconclusive. Even the auxiliary residue modulo \(p^3\) does not justify reading off an additional digit of \(AT(n)\). The comparison with previously covered families is a sieve against an explicit list only.

## Sources and scope

The closest techniques are in Nils Juenemann's [26, 94 and 118, Sections 2–4 and 7](https://hexagonmath.org/pdf/2611.01286v1#page=21). His full-layer reduction is used directly. Freeing the distinguished permutation and dividing by the factorial uses the even parity of \(k\). When \(k\) is odd, the symmetric signed sum cancels under a common transposition. The present argument uses a conjugation orbit to discard the first derivative, keeps the identity fixed and counts forced and free blocks separately. The new computation reduces the \(k=3\) pairing to the explicit integer triangle. The general factorial-sum argument follows the pattern of his [criterion for odd offsets](https://hexagonmath.org/pdf/2612.00602v2#page=2).

The concrete comparison is [Juenemann on \(2p+1\), Section 5.3](https://hexagonmath.org/pdf/2612.00953v1#page=11), which lists exactly the five odd composite gaps below 100 relative to the results discussed there. His [values for orders 11–16](https://hexagonmath.org/pdf/2611.01511v1#page=2) and [Berndsen, Table 2.2 and Theorem 2.25](https://pure.tue.nl/ws/portalfiles/portal/47046131/739259-1.pdf) supply controls and the \(q+2\) comparison. A literature search located no earlier proof for these five orders. Priority remains subject to independent checking. The divisibility lemma at \(2p-1\) in `Bridge.lean` is a direct specialization of the existing Lucas result. No priority claim is made for it.

The imported [Latin squares library](https://github.com/totallyunknown/latin-squares-lean/tree/alon-tarsi-26-v1) is under the [Apache 2.0 license](lean/LICENSE). See the [attribution and modifications](lean/NOTICE). The exact Mathlib revision is `5ed2965256430c3649e86755f9576b54eca72435`. To compare the upstream tree again, run `python3 -B experiments/audit.py evidence /path/to/alon-tarsi-26-v1.tar.gz`. The transcription of the published conjecture uses Drisko's explicit restatement, as detailed in the review sheet.
