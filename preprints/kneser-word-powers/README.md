# Consecutive powers of signed Kneser and word matrices

[Jon McBee](https://orcid.org/0009-0000-7524-4470) · Independent Researcher, Coracle · December 12, 2026

[Manuscript](manuscript.pdf) · [Standalone TeX](paper/main.tex)

**Unrefereed preprint.** OpenAI Codex contributed substantially to the mathematical arguments, formalization, computational checks and writing. No independent human review or priority determination is claimed.

## Two different conclusions

For the signed adjacency matrix \(K=(-1)^u A\) of the disjointness graph on \(u\)-subsets of \(t+2u\) points, the gcd of the entries of \(K^{m+1}-K^m\) equals
\[
\left(\gcd_{1\le j\le u}\binom{t+j}{j}\right)^m
\qquad(t\ge0,\ u\ge1,\ m\ge0).
\]
For the related signed word matrix of rank \(a\ge2\) with \(t\ge1\), there are divisibility bounds. Consecutive powers agree modulo a prime \(p\) exactly when \(m\ge a-1\) and \(t+1\) is a positive power of \(p\). This covers the full labelled word matrix. No assertion about higher Smith factors or exterior quotients is needed.

## Verification

Read the [word problem](proofs/review/Original.md) and the [gcd questions](proofs/review/Content.md). Compare the [word](proofs/review/Statement.lean) and [gcd](proofs/review/ContentQuestion.lean) statements with the manuscript. The [exact content proof](proofs/lean/Tilt/Exact.lean) and [all-rank implication](proofs/lean/Tilt/AllRanks.lean) use divisibility on integer functions. The passage to convergence over the p-adic integers uses the completeness argument on page 5.

Run the following checks with Python 3.9 or later and assertions enabled.

```sh
python3 -B proofs/checks/audit.py
python3 -B proofs/checks/kneser.py
```

The audit checks archived build, axiom and replay records. The second program reconstructs [the Kneser tests](proofs/evidence/kneser.log). It compares a column of each of 15 subset matrices with an orbit calculation by symmetry. It also checks 2,420 pairs of parameters at each of 19 exponents. The literal tests do not cover the full parameter space.

For a clean build use Elan and the pinned dependencies for Lean 4.34.0. With the toolchain installed, run

```sh
cd proofs/lean
lake exe cache get
lake build Tilt
lake env lean Check.lean
lake env leanchecker -v --fresh Tilt
```

See [Ducey et al.](https://arxiv.org/pdf/2310.09227v2#page=14) for related Smith group reductions in the Johnson scheme and [Ercan, Appendix C](https://arxiv.org/pdf/2612.11180v1#page=108) for the motivating exterior transfer.

## Typesetting

The manuscript was built with Tectonic. It also compiles with two runs of `pdflatex -no-shell-escape main.tex` from the `paper` directory. In a separate source distribution, keep the accompanying PDF at the top level as `manuscript.pdf`.
