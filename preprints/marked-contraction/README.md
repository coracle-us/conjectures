# A four-thirds bound from one marked contraction

[Statement and notation](../2026-12-13-results.md#a-four-thirds-bound-from-one-marked-contraction)

This formal supplement accompanies the December 13, 2026 research digest. Jon McBee directed this work. OpenAI Codex generated the proofs and text. No human verification or peer review is claimed.

## Reproduce the check

Use Lean 4.33.1 and mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. Set PKGROOT to the .lake/packages directory of a project with that mathlib version compiled. For instance, if the project is under math-project in your home directory, run the following here.

~~~sh
PKGROOT="$HOME/math-project/.lake/packages" bash checkOnePort.sh --replay
~~~

The script builds fifteen modules in a fresh directory, prints the dependencies of twelve statements and runs a fresh kernel replay. The reported axioms are propext, Classical.choice and Quot.sound.

## Reading the theorem

[Basis.lean](Basis.lean) defines the four families after stripping the marks. The two equations involve just the families from bases containing the first mark. In the inclusion sums, the set differences are singletons since bases have equal size. The weight of a family is the sum of the product weights of its members.

[Corr.Pair.tested_contraction](OnePort.lean) proves positivity of both denominator terms, identifies the common scalar, and proves the strict four-thirds bound and the overlap inequality. Internal lemmas use reversed marks. The final theorem restores the order of the statement above.

This supplement makes no claim that the linear test holds on every matroid. The original code is under the [MIT license](LICENSE). The exposition is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Dependencies retain their respective licenses.
