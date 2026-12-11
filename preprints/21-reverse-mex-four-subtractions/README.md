# Preprint 21 · Reverse mex after adjoining a fourth subtraction

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25106177.svg)](https://doi.org/10.5281/zenodo.25106177)

**Jon McBee** · Independent Researcher, Coracle · [ORCID 0009-0000-7524-4470](https://orcid.org/0009-0000-7524-4470)
**Version 1.0** · 11 December 2026 · [Zenodo](https://zenodo.org/records/25106177) · [Concept DOI 10.5281/zenodo.25106176](https://doi.org/10.5281/zenodo.25106176) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Read the [paper](main.pdf) or its [LaTeX source](main.tex). The construction concerns ordinary normal play without a pass. In the first example, $S=\{2,5,6,7\}$ has period word `001102132233`. At heap 3 the only legal move reaches a losing position. The four successors have values 2, 2, 2 and 3, so reverse mex incorrectly gives zero.

Theorem 2 classifies the least period and both kinds of reversal for **every** $m\ge1$ and $d>4m+2$ in $S=\{2,4m+1,4m+2,d\}$. The false-zero fraction is at most $1/12$ in this family, with equality exactly at $d=8m-1$. Theorem 4 counts the discrepancy for arbitrary periodic zero sets with four indexed shifts. The extension of the $1/12$ bound to all four-move games remains open here.

The starting point is the [three-move reverse-mex paper](https://doi.org/10.5281/zenodo.25100379). Section 4 gives the relation to Manabe's three-move classification, Ho's expansion criterion and prior work on adjoining moves.

## Statement-only inputs

* [Mathematical statements I–V](supplement/ORIGINAL.md)
* [Lean 4 propositions and definitions](supplement/FourMove/Statements.lean)
* [Toolchain pin](supplement/lean-toolchain)

For a fresh blind review, provide only the relevant statement file or both files, together with the toolchain pin. The declarations use only `Std`. From `supplement`, `lean FourMove/Statements.lean` checks that the propositions elaborate. Elaborating declarations alone establishes no theorem.

| ID | Paper | Lean proposition | Proof |
|---|---|---|---|
| I | Lemma 5 | `TripleClaim` | [`FourMove.triple`](supplement/FourMove/Family.lean) |
| II | Corollary 3 | `FamilyClaim` | [`FourMove.family`](supplement/FourMove/Family.lean) |
| III | Theorem 2, period and reversal | `ExtensionClaim` | [`FourMove.extension_rule`](supplement/FourMove/Least.lean) |
| IV | Theorem 4 | `BalanceClaim` | [`FourMove.balance`](supplement/FourMove/Balance.lean) |
| V | Equation (4) | `DamageClaim` | [`FourMove.damage`](supplement/FourMove/Damage.lean) |

Statement II uses the parameter $t$ where the paper uses $\ell$. Theorem 2 reserves $t$ for the quotient of $u$ by four. In the special family $\ell=t+1$ and $k=0$. The augmented set has no pass. Statement IV counts slots, including repetitions. In I the duplicated slot has no effect on membership. The proof files and mathematical statements are the reviewed versions.

## Reproduce the checks

From the unpacked directory run

```sh
shasum -a 256 -c SHA256SUMS
bash supplement/reproduce.sh
```

The script creates a new temporary directory. It copies source files there, without build artifacts. Use Bash, Lean 4.33.1 with Lake and leanchecker, Python 3.9 or later with assertions enabled, and a C++17 compiler supporting `unsigned __int128` such as Clang or GCC. Lean has no third-party dependencies. The numerical checks use integers only. The script stops on a failed check and leaves the temporary directory available for inspection.

The [run log](supplement/verification.log) records the 11-job build, theorem statements, all five axiom sets, kernel replay, independent supplementary checks, and two finite censuses. The core formal commands, run by the script in the fresh directory, are

```sh
lake build
lake env lean Audit.lean
lake env leanchecker FourMove
```

For each theorem the expected axiom list is exactly `[propext, Classical.choice, Quot.sound]`. The script checks the names and every list, as well as scanning all Lean inputs for placeholders and unapproved constructs. The archive contains no compiled Lean files.

To check only the examples and displayed digit tables, run `python3 -E -B supplement/paper_checks.py`. It checks transcribed table entries against the defining recurrence for 1,980 enlarged games. The larger empirical runs are described on the last page of the paper. The full Grundy and binary counts overlap and should never be summed.

## How to read the proof sources

* [Family](supplement/FourMove/Family.lean) checks the two literal repeated words with the initial legal boundary as well as the periodic boundary. [Transfer](supplement/FourMove/Transfer.lean), [Residues](supplement/FourMove/Residues.lean) and [Extension](supplement/FourMove/Extension.lean) handle the varying fourth move.
* [Least](supplement/FourMove/Least.lean) proves primitivity of the zero pattern. [Damage](supplement/FourMove/Damage.lean) counts the progression of false zeros. [Balance](supplement/FourMove/Balance.lean) proves the four-shift identity separately.
* [Bridge](supplement/review/Bridge.lean) checks encodings against literal words, option lists and signed counts. [Phase](supplement/review/Phase.lean) compares the two ways of indexing the appended patterns. [SemanticAudit](supplement/review/SemanticAudit.lean) prints axiom lists for the bridge lemmas.
* [symbolic.py](supplement/review/symbolic.py) and [families.py](supplement/review/families.py) are an independent parametric check. For III and V the paper gives the argument extending the two checked values of $k$ to arbitrary $k$. [finite.py](supplement/review/finite.py) and [circles.py](supplement/review/circles.py) are finite controls.
* [check.py](supplement/check.py) computes complete Grundy windows. [outcomes.cpp](supplement/outcomes.cpp) independently detects cycles of binary outcomes. Neither is used to prove a Lean theorem.

The source corpus for the investigation is [coracle-us/conjectures at e6303f55](https://github.com/coracle-us/conjectures/tree/e6303f55ffd6f44e4c2195a37e684640734958c4). No checkout of that repository is needed for the supplement.

## Optional test of the open question

The test in [circle_bound.cpp](supplement/circle_bound.cpp) drops the requirement that the cycle arise from play at heap zero. For each $1\le p\le37$ it considers binary zero patterns $Z$ on the circle and sets of four distinct nonzero shift residues $S$. The hypothesis is $Z+S=G\setminus Z$ on $G=\mathbb Z/p\mathbb Z$. It tests whether $12h>p$ with $h$ equal to the size of $G\setminus(Z\cup(Z-S))$.

A representative of each rotation suffices. The program checks the necklace count by Burnside's formula. It discards zero patterns outside $p/5\le |Z|\le p/2$ since the four translates must cover the complement and each must be disjoint from $Z$. It restores all rotations and orderings in the labeled totals. Periods need not be minimal. The counts for $p\le14$ agree with [circles.py](supplement/review/circles.py) after excluding repeated residues.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror supplement/circle_bound.cpp -o circle_bound
./circle_bound 37 > circle37.txt
diff -u supplement/circle37.log circle37.txt
```

[The exact run](supplement/circle37.log) found no violation in 288,349,872 admissible labeled patterns with ordered distinct shifts across the 37 periods. Equality occurred at periods 12, 24 and 36. This bounded check is separate from the proofs and from the game's anchored census. A counterexample on a circle alone would still require an ordinary-play realization to answer the paper's question.

## Typeset the paper

Tectonic 0.17.0 built the included ten-page PDF. To typeset into a separate directory run

```sh
mkdir -p typeset
tectonic --keep-logs -o typeset main.tex
```

The first invocation may need the standard TeX bundle. With those files cached one may add `-C`. Creation timestamps may differ between builds.
