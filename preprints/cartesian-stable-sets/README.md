# Two weighted inequalities for disjoint independent sets

[Statement, examples and references](../2026-12-13-results.md#two-disjoint-independent-sets-in-a-cartesian-product)

This formal supplement accompanies the December 13, 2026 research digest. Jon McBee directed this work. OpenAI Codex generated the proofs and text. No human verification or peer review is claimed.

## Reproduce the check

Use Lean 4.33.1 and compiled mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. From this directory, point PKGROOT at the .lake/packages directory of that compiled project. For example, if the project is under math-project in your home directory, run

~~~sh
PKGROOT="$HOME/math-project/.lake/packages" bash checkCartesian.sh --replay
~~~

The script writes compiled files to a fresh directory. It builds eight modules, prints seven axiom reports and runs the Lean kernel checker in fresh mode. Each report lists only propext, Classical.choice and Quot.sound.

## What the proof establishes

[Profile.lean](Profile.lean) represents an ordered pair of disjoint independent sets by an independent set in the Cartesian product with one edge. The two layers record the sets. [Best.lean](Best.lean) takes the maximum with zero. The theorems cover any probability weights, including zero weights.

| Theorem | Quantity |
|---|---|
| [Cart.product_profile](Linear.lean) | The linear expression $B_G(t,d)$ |
| [Cart.product_eta](Cartesian.lean) | The quadratic expression $E_G(d)$ |

The examples in the digest are separate written arguments. Applications to marked matroids are outside this proof.

The original code is under the [MIT license](LICENSE). The exposition is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their respective licenses.
